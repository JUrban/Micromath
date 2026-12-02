// Untrusted host preparation only. Every emitted witness is still checked by
// the existing mathematical proof consumers; this module introduces no facts.
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <deque>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
struct Error : std::runtime_error { using std::runtime_error::runtime_error; };
struct Object {
    PyObject* value;
    explicit Object(PyObject* p):value(p) { if (!p) throw Error("Python operation failed"); }
    ~Object() { Py_DECREF(value); }
    Object(const Object&)=delete;
};
PyObject* failure(const std::exception& e) {
    if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError,e.what());
    return nullptr;
}
int64_t integer(PyObject* p) {
    const auto n=PyLong_AsLongLong(p);
    if (PyErr_Occurred()) throw Error("integer outside native preparation range");
    return n;
}
bool canonical(PyObject* p) {
    if (PyTuple_CheckExact(p) || PyList_CheckExact(p)) return false;
    PyObject* flag=PyObject_GetAttrString(p,"_canonical_tables");
    if (!flag) {
        if (PyErr_ExceptionMatches(PyExc_AttributeError)) { PyErr_Clear();return false; }
        throw Error("source marker lookup failed");
    }
    Object owned(flag);
    const int result=PyObject_IsTrue(flag);
    if (result<0) throw Error("source marker evaluation failed");
    return result!=0;
}
void number(std::string& out,int64_t n) {
    char buffer[32];const auto result=std::to_chars(buffer,buffer+sizeof(buffer),n);
    out.append(buffer,result.ptr);
}

struct Archive {
    std::vector<PyObject*> pending;
    explicit Archive(PyObject* root) { pending.push_back(Py_NewRef(root)); }
    ~Archive() { for (auto* p:pending) Py_DECREF(p); }
    bool next(std::string& out) {
        out.reserve(65536);
        while (!pending.empty() && out.size()<65536) {
            Object item(pending.back());pending.pop_back();PyObject* p=item.value;
            if (PyLong_Check(p)) {
                int overflow=0;const auto n=PyLong_AsLongLongAndOverflow(p,&overflow);
                if (PyErr_Occurred()) throw Error("invalid proposal numeral");
                if (overflow<0 || (!overflow && n<0)) throw Error("negative proposal numeral");
                out+="n ";
                if (overflow || !PyLong_CheckExact(p)) {
                    Object text(PyObject_Str(p));Py_ssize_t size;
                    const char* data=PyUnicode_AsUTF8AndSize(text.value,&size);
                    if (!data) throw Error("invalid proposal numeral");
                    out.append(data,size);
                } else number(out,n);
                out+=' ';
            } else if (PyTuple_Check(p) || PyList_Check(p)) {
                const bool pair=PyTuple_Check(p),source=canonical(p);
                const Py_ssize_t size=pair?PyTuple_GET_SIZE(p):PyList_GET_SIZE(p);
                if ((pair || source) && size!=2) throw Error("unexpected proposal constructor");
                if (source) out+="s ";
                if (pair || source) out+="p ";
                else { out+="l ";number(out,size);out+=' '; }
                for (Py_ssize_t i=size;i-->0;) {
                    auto* child=pair?PyTuple_GET_ITEM(p,i):PyList_GET_ITEM(p,i);
                    pending.push_back(Py_NewRef(child));
                }
            } else throw Error("unexpected proposal constructor");
        }
        return !out.empty();
    }
};
struct ArchiveIterator { PyObject_HEAD Archive* state; };
PyTypeObject archive_type=[] {
    PyTypeObject type{};
    const PyVarObject header[]={PyVarObject_HEAD_INIT(nullptr,0)};
    type.ob_base=header[0];return type;
}();
void archive_destroy(ArchiveIterator* self) {
    delete self->state;Py_TYPE(self)->tp_free(reinterpret_cast<PyObject*>(self));
}
PyObject* archive_next(ArchiveIterator* self) {
    try {
        if (!self->state) return nullptr;
        std::string out;
        if (!self->state->next(out)) return nullptr;
        return PyBytes_FromStringAndSize(out.data(),out.size());
    } catch (const std::exception& e) {
        delete self->state;self->state=nullptr;
        return failure(e);
    }
}
PyObject* archive_chunks(PyObject*,PyObject* value) {
    auto* result=PyObject_New(ArchiveIterator,&archive_type);
    if (!result) return nullptr;
    result->state=nullptr;
    try { result->state=new Archive(value);return reinterpret_cast<PyObject*>(result); }
    catch (const std::exception& e) { Py_DECREF(result);return failure(e); }
}

struct Interval { int64_t lo,hi; };
using Box=std::vector<Interval>;
using Boxes=std::vector<Box>;
Box box(PyObject* value) {
    Object rows(PySequence_Fast(value,"interval box required"));Box result;
    const auto size=PySequence_Fast_GET_SIZE(rows.value);result.reserve(size);
    for (Py_ssize_t i=0;i<size;++i) {
        Object row(PySequence_Fast(PySequence_Fast_GET_ITEM(rows.value,i),"interval required"));
        if (PySequence_Fast_GET_SIZE(row.value)!=2) throw Error("interval must have two bounds");
        result.push_back({integer(PySequence_Fast_GET_ITEM(row.value,0)),integer(PySequence_Fast_GET_ITEM(row.value,1))});
    }
    return result;
}
Boxes boxes(PyObject* value) {
    Object rows(PySequence_Fast(value,"box table required"));Boxes result;
    const auto size=PySequence_Fast_GET_SIZE(rows.value);result.reserve(size);
    for (Py_ssize_t i=0;i<size;++i) result.push_back(box(PySequence_Fast_GET_ITEM(rows.value,i)));
    return result;
}
struct BoundTables { Boxes targets,sources; };
constexpr const char* tables_name="um.four-color.bound-tables";
void tables_destroy(PyObject* p) { delete static_cast<BoundTables*>(PyCapsule_GetPointer(p,tables_name)); }
PyObject* bound_tables(PyObject*,PyObject* args) {
    PyObject *targets,*sources;
    if (!PyArg_ParseTuple(args,"OO",&targets,&sources)) return nullptr;
    try {
        BoundTables data{boxes(targets),boxes(sources)};
        auto* tables=new BoundTables(std::move(data));
        auto* result=PyCapsule_New(tables,tables_name,tables_destroy);
        if (!result) delete tables;
        return result;
    } catch (const std::exception& e) { return failure(e); }
}
bool empty(Interval a) { return a.hi && a.hi<=a.lo; }
bool subset(const Box& a,const Box& b) {
    if (a.size()<b.size()) return false;
    for (size_t i=0;i<b.size();++i) if (!empty(a[i]) &&
        !(a[i].lo>=b[i].lo && (!b[i].hi || (a[i].hi && a[i].hi<=b[i].hi)))) return false;
    return true;
}
bool disjoint(const Box& a,const Box& b) {
    for (size_t i=0;i<std::min(a.size(),b.size());++i) {
        const auto upper=!b[i].hi?a[i].hi:!a[i].hi?b[i].hi:std::min(a[i].hi,b[i].hi);
        if (upper && upper<=std::max(a[i].lo,b[i].lo)) return true;
    }
    return false;
}
PyObject* classify(PyObject*,PyObject* args) {
    PyObject *capsule,*value;
    if (!PyArg_ParseTuple(args,"OO",&capsule,&value)) return nullptr;
    auto* tables=static_cast<BoundTables*>(PyCapsule_GetPointer(capsule,tables_name));
    if (!tables) return nullptr;
    try {
        const auto query=box(value);bool bad=false;size_t forced=0;
        for (auto r:query) if (empty(r)) { bad=true;break; }
        Object contained(PySet_New(nullptr)),possible(PyList_New(0));
        if (!bad) {
            for (size_t i=0;i<tables->targets.size();++i) {
                const auto& target=tables->targets[i];
                if (subset(query,target)) {
                    Object index(PyLong_FromSize_t(i));
                    if (PySet_Add(contained.value,index.value)) throw Error("target set allocation failed");
                }
                if (!disjoint(query,target)) {
                    Object index(PyLong_FromSize_t(i));
                    if (PyList_Append(possible.value,index.value)) throw Error("target list allocation failed");
                }
            }
            for (const auto& source:tables->sources) forced+=subset(query,source);
        }
        Object ordered(PyList_AsTuple(possible.value));
        return Py_BuildValue("NONn",PyBool_FromLong(bad),contained.value,Py_NewRef(ordered.value),Py_ssize_t(forced));
    } catch (const std::exception& e) { return failure(e); }
}

PyObject* list(const std::vector<int>& values) {
    Object result(PyList_New(values.size()));
    for (size_t i=0;i<values.size();++i) {
        auto* value=PyLong_FromLong(values[i]);if (!value) throw Error("map allocation failed");
        PyList_SET_ITEM(result.value,i,value);
    }
    return Py_NewRef(result.value);
}
int cycles(const std::vector<int>& p) {
    std::vector<bool> seen(p.size());int count=0;
    for (size_t start=0;start<p.size();++start) if (!seen[start]) {
        int j=int(start);
        while (j>=0 && size_t(j)<p.size() && !seen[j]) { seen[j]=true;j=p[j]; }
        if (j!=int(start)) throw Error("configuration permutation cycle");
        ++count;
    }
    return count;
}
std::vector<int> integers(PyObject* value) {
    Object seq(PySequence_Fast(value,"integer table required"));std::vector<int> result;
    const auto size=PySequence_Fast_GET_SIZE(seq.value);result.reserve(size);
    for (Py_ssize_t i=0;i<size;++i) {
        const auto n=integer(PySequence_Fast_GET_ITEM(seq.value,i));
        if (n<0 || n>INT32_MAX) throw Error("map table integer outside range");
        result.push_back(int(n));
    }
    return result;
}
PyObject* field(PyObject* dict,const char* name) {
    if (!PyDict_Check(dict)) throw Error("map record required");
    auto* value=PyDict_GetItemString(dict,name);
    if (!value) throw Error(std::string("missing map field: ")+name);
    return value;
}
struct Orbits {
    std::vector<int> labels,reps;
    std::vector<std::vector<int>> rows;
    explicit Orbits(const std::vector<int>& permutation):labels(permutation.size(),-1) {
        for (size_t start=0;start<permutation.size();++start) if (labels[start]<0) {
            std::vector<int> row;int j=int(start);
            while (j>=0 && size_t(j)<labels.size() && labels[j]<0) {
                labels[j]=int(rows.size());row.push_back(j);j=permutation[j];
            }
            if (j!=int(start)) throw Error("map permutation cycle");
            reps.push_back(int(start));rows.push_back(std::move(row));
        }
    }
    PyObject* table() const {
        Object result(PyList_New(labels.size()));
        for (const auto& row:rows) {
            Object value(list(row));
            for (int j:row) PyList_SET_ITEM(result.value,j,Py_NewRef(value.value));
        }
        return Py_NewRef(result.value);
    }
};
PyObject* structure_witnesses(PyObject*,PyObject* graph) {
    try {
        auto* map=field(graph,"dart_map");
        const auto edge=integers(field(map,"edge")),node=integers(field(map,"node")),
                   face=integers(field(map,"face")),ring=integers(field(map,"ring")),
                   contract=integers(field(map,"contract"));
        const int n=int(edge.size());
        if (!n || int(node.size())!=n || int(face.size())!=n) throw Error("map permutation sizes");
        for (const auto* p:{&edge,&node,&face}) {
            auto ordered=*p;std::sort(ordered.begin(),ordered.end());
            for (int i=0;i<n;++i) if (ordered[i]!=i) throw Error("map permutation carrier");
        }
        for (int i=0;i<n;++i) if (node[face[edge[i]]]!=i || edge[i]==i || edge[edge[i]]!=i)
            throw Error("map identity/plainness");
        const Orbits nodes(node),faces(face);const int nv=int(faces.rows.size());
        for (int i=0;i<n;++i) if (faces.labels[i]==faces.labels[edge[i]]) throw Error("bridgeless map");
        std::vector<bool> seen(n);std::vector<int> todo{0};seen[0]=true;
        while (!todo.empty()) {
            const int i=todo.back();todo.pop_back();
            for (int j:{edge[i],node[i],face[i]}) if (!seen[j]) { seen[j]=true;todo.push_back(j); }
        }
        if (std::count(seen.begin(),seen.end(),true)!=n || int(nodes.rows.size())+nv!=n/2+2)
            throw Error("connected planar map");
        if (ring.size()<3) throw Error("short map ring");
        std::vector<bool> on_ring(n),band(nv),kernel(nv,true);
        for (size_t i=0;i<ring.size();++i) {
            const int x=ring[i];
            if (x>=n || band[faces.labels[x]] || node[x]!=ring[(i+1)%ring.size()]) throw Error("face-simple node ring");
            const auto arity=faces.rows[faces.labels[x]].size();
            if (arity<3 || arity>6) throw Error("ring face arity");
            on_ring[x]=true;band[faces.labels[x]]=true;kernel[faces.labels[x]]=false;
        }
        for (int i=0;i<n;++i) if (!on_ring[i] && nodes.rows[nodes.labels[i]].size()!=3)
            throw Error("quasicubic map");
        std::vector<std::vector<bool>> adjacent(nv,std::vector<bool>(nv));
        for (int i=0;i<n;++i) adjacent[faces.labels[i]][faces.labels[edge[i]]]=true;
        auto common=[&](int a,int b) {
            for (int z=0;z<nv;++z) if (kernel[z] && adjacent[a][z] && adjacent[b][z]) return z;
            return -1;
        };
        int center=-1;
        for (int a=0;a<nv && center<0;++a) if (kernel[a]) {
            bool good=true;
            for (int b=0;b<nv;++b) if (kernel[b] && common(a,b)<0) { good=false;break; }
            if (good) center=a;
        }
        if (center<0) throw Error("radius two kernel");
        if (contract.empty() || contract.size()>4) throw Error("contract size 1..4");
        std::vector<int> ends;std::vector<bool> endpoint_nodes(nodes.rows.size()),endpoint_faces(nv);
        for (int x:contract) {
            if (x>=n) throw Error("contract carrier");
            for (int y:{x,edge[x]}) {
                const int label=nodes.labels[y];
                if (on_ring[y] || endpoint_nodes[label]) throw Error("off-ring node-simple contract");
                endpoint_nodes[label]=true;endpoint_faces[faces.labels[y]]=true;ends.push_back(y);
            }
        }
        int triad=0,missing=0;bool found=false;
        if (contract.size()==4) {
            for (int f=0;f<nv && !found;++f) if (kernel[f]) {
                int incidences=0;
                for (int x:faces.rows[f]) incidences+=endpoint_faces[faces.labels[edge[x]]];
                if (incidences>2) for (int x:ends) if (!adjacent[f][faces.labels[x]]) {
                    triad=faces.reps[f];missing=x;found=true;break;
                }
            }
            if (!found) throw Error("four-edge contract requires kernel triad");
        }
        std::vector<std::vector<int>> inverse(n);
        for (int i=0;i<n;++i) for (int j:{edge[i],node[i],face[i]}) inverse[j].push_back(i);
        std::vector<int> parent(n),rank(n,-1);rank[0]=0;std::deque<int> queue{0};
        while (!queue.empty()) {
            const int p=queue.front();queue.pop_front();
            for (int i:inverse[p]) if (rank[i]<0) { rank[i]=rank[p]+1;parent[i]=p;queue.push_back(i); }
        }
        Object radius(PyList_New(n));
        for (int i=0;i<n;++i) {
            int z=0,a=0,b=0;
            if (!band[faces.labels[i]]) {
                const int c=common(center,faces.labels[i]);z=faces.reps[c];
                for (int x:faces.rows[center]) if (faces.labels[edge[x]]==c) { a=x;break; }
                for (int x:faces.rows[faces.labels[i]]) if (faces.labels[edge[x]]==c) { b=x;break; }
            }
            auto* row=Py_BuildValue("i(ii)",z,a,b);if (!row) throw Error("radius witness allocation");
            PyList_SET_ITEM(radius.value,i,row);
        }
        std::vector<std::vector<int>> neighbors(nv);
        Object graph_edges(PySequence_Fast(field(graph,"edges"),"graph edges required"));
        for (Py_ssize_t i=0;i<PySequence_Fast_GET_SIZE(graph_edges.value);++i) {
            const auto row=integers(PySequence_Fast_GET_ITEM(graph_edges.value,i));
            if (row.size()!=2 || row[0]>=nv || row[1]>=nv) throw Error("graph edge carrier");
            neighbors[row[0]].push_back(row[1]);neighbors[row[1]].push_back(row[0]);
        }
        Object adjacency(PyList_New(nv));
        for (int i=0;i<nv;++i) {
            std::sort(neighbors[i].begin(),neighbors[i].end());PyList_SET_ITEM(adjacency.value,i,list(neighbors[i]));
        }
        Object no(nodes.table()),fo(faces.table()),t(Py_BuildValue("ii",triad,missing));
        return Py_BuildValue("[NNNNNN OONN OiO NN OOO]",list(edge),list(node),list(face),list(ring),list(contract),list(ends),
            no.value,fo.value,list(parent),list(rank),radius.value,faces.reps[center],t.value,
            list(faces.labels),list(faces.reps),adjacency.value,field(graph,"ring"),field(graph,"contract"));
    } catch (const std::exception& e) { return failure(e); }
}
PyObject* configuration_map(PyObject*,PyObject* program) {
    try {
        Object ops(PySequence_Fast(program,"configuration program required"));
        std::vector<int> edge{1,0},node{1,0},face{0,1},refs;int root=1;
        auto extend=[&](bool u) {
            const auto e=edge,n=node,f=face;const int x=root,a=int(e.size()),b=a+1;
            edge.push_back(b);edge.push_back(a);root=a;node.resize(a+2);face.resize(a+2);
            if (u) {
                for (int i=0;i<a;++i) { node[i]=i==n[x]?a:n[i];face[i]=f[i]==n[x]?b:f[i]; }
                node[a]=b;node[b]=n[n[x]];face[a]=a;face[b]=n[x];
            } else {
                const bool long_ring=f[e[x]]!=n[x];
                for (int i=0;i<a;++i) {
                    node[i]=i==x?b:n[n[i]]==x?a:n[i];
                    face[i]=i==e[f[e[x]]]?b:i==e[n[x]]?a:f[i];
                }
                node[a]=long_ring?n[x]:a;node[b]=f[e[x]];
                face[a]=x;face[b]=long_ring?f[e[f[e[x]]]]:a;
            }
            for (size_t i=0;i<edge.size();++i) if (node[face[edge[i]]]!=int(i))
                throw Error("configuration map identity");
            if (cycles(node)-int(edge.size())/2+cycles(face)!=2) throw Error("configuration Euler count");
        };
        const auto size=PySequence_Fast_GET_SIZE(ops.value);
        for (Py_ssize_t i=size;i-->0;) {
            auto* op=PySequence_Fast_GET_ITEM(ops.value,i);
            const char* text=PyUnicode_AsUTF8(op);if (!text) throw Error("configuration operation required");
            const int x=root,nx=node[root];
            if (std::string(text)!="H" && std::string(text)!="Y") {
                int degree=1;for (int j=nx;j!=x;j=node[j]) ++degree;
                Object value(PyLong_FromUnicodeObject(op,10)),d(PyLong_FromLong(degree));
                const int greater=PyObject_RichCompareBool(value.value,d.value,Py_GT);
                if (greater<0) throw Error("invalid configuration rotation");
                if (!greater) {
                    Object remainder(PyNumber_Remainder(value.value,d.value));
                    const int steps=(degree-int(integer(remainder.value)))%degree;
                    for (int j=0;j<steps;++j) root=node[root];
                }
                continue;
            }
            extend(true);extend(false);
            if (text[0]=='H') { extend(false);refs.insert(refs.begin(),{face[root],nx,x}); }
            else if (i!=size-1) refs.insert(refs.begin(),nx);
        }
        return Py_BuildValue("NNNiN",list(edge),list(node),list(face),root,list(refs));
    } catch (const std::exception& e) { return failure(e); }
}
PyMethodDef methods[]={
    {"archive_chunks",archive_chunks,METH_O,"Stream the exact untrusted witness encoding."},
    {"bound_tables",bound_tables,METH_VARARGS,"Prepare immutable interval tables."},
    {"classify",classify,METH_VARARGS,"Classify one box, preserving target multiplicities."},
    {"configuration_map",configuration_map,METH_O,"Construct and audit a reference H/Y/R map."},
    {"structure_witnesses",structure_witnesses,METH_O,"Audit a map and construct its structural witnesses."},
    {nullptr,nullptr,0,nullptr}
};
PyModuleDef module={PyModuleDef_HEAD_INIT,"_um_four_color_host",nullptr,-1,methods,nullptr,nullptr,nullptr,nullptr};
}
PyMODINIT_FUNC PyInit__um_four_color_host() {
    archive_type.tp_name="_um_four_color_host.ArchiveChunks";
    archive_type.tp_basicsize=sizeof(ArchiveIterator);
    archive_type.tp_flags=Py_TPFLAGS_DEFAULT;
    archive_type.tp_dealloc=reinterpret_cast<destructor>(archive_destroy);
    archive_type.tp_iter=PyObject_SelfIter;
    archive_type.tp_iternext=reinterpret_cast<iternextfunc>(archive_next);
    if (PyType_Ready(&archive_type)<0) return nullptr;
    return PyModule_Create(&module);
}
