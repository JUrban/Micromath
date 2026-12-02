// Untrusted proposal search. The selected witness is reconstructed in Python
// and subsequently checked by the existing uM quiz and presentation proofs.
#include <cstdint>

namespace {
struct Row {
    int32_t tag, arity, left, right;
};

// The Python navigation remains the reference and reconstructs every selected
// witness. These tables only accelerate the untrusted candidate search.
struct Box {
    const int32_t* intervals;
    int32_t n;
    int32_t sector(int32_t i) const { return (i+n)%n; }
    int32_t location(int32_t kind, int32_t i) const { return kind*n+sector(i); }
    int32_t arity(int32_t i, int32_t field) const {
        const int32_t* cell = intervals+2*(5*sector(i)+field);
        return int64_t(cell[1]) == int64_t(cell[0])+1 ? cell[0] : 0;
    }
    int32_t inner(int32_t kind, int32_t i) const {
        const int32_t d=arity(i-1,0), j=kind-13;
        return 5<=d && d<=8 && 2<=j && j<=d-2 ? d : 0;
    }
    int32_t degree(int32_t kind, int32_t i) const {
        if (kind>=15) return inner(kind,i);
        if (kind==1) return n;
        if (kind==2 || kind==5) return arity(i-1,0);
        if (kind==3 || kind==6) return arity(i,0);
        if (kind==4 || kind==7) return arity(i,1);
        if (kind==11) return arity(i-1,1);
        const int64_t f=int64_t(arity(i-1,0))-5;
        if (kind>=8 && kind<=10 && 0<=kind-8 && kind-8<f && f<4)
            return arity(i-1,int32_t(1+f-(kind-8)));
        if (kind>=12 && kind<=14 && 0<=kind-12 && kind-12<f && f<4)
            return arity(i-1,kind-10);
        return 0;
    }
    int32_t fan(int32_t i, int32_t base) const {
        const int32_t d=arity(i,0);
        return 5<=d && d<=8 ? base+d-5 : 0;
    }
    int32_t step(int32_t kind, int32_t i, bool left) const {
        if (kind>=15) {
            const int32_t d=inner(kind,i);
            return location(d && !left ? d-(kind-13)+4 : 0,i);
        }
        if ((left && kind==4) || (!left && kind==6)) return location(fan(i,7),i+1);
        if ((left && kind==5) || (!left && kind==4)) return location(fan(i-1,11),i);
        if (left) {
            switch (kind) {
                case 1:return location(2,i-1);
                case 2:return location(4,i);
                case 3:return location(3,i+1);
                case 6:return location(1,i);
                case 7:case 8:case 9:case 10:return location(kind-1,i);
            }
        } else {
            switch (kind) {
                case 1:return location(3,i+1);
                case 2:return location(2,i-1);
                case 3:return location(4,i);
                case 5:return location(1,i);
                case 11:return location(5,i-1);
                case 12:case 13:case 14:return location(kind-1,i);
            }
        }
        return location(0,i);
    }
    void navigation(int32_t* degrees, int32_t* left, int32_t* right) const {
        for (int32_t k=0;k<20;++k) for (int32_t i=0;i<n;++i) {
            const int32_t z=location(k,i);
            degrees[z]=degree(k,i);left[z]=step(k,i,true);right[z]=step(k,i,false);
        }
    }
};

bool fits(const Row* rows, int32_t row, int32_t location,
          const int32_t* degrees, const int32_t* left, const int32_t* right) {
    const Row& node = rows[row];
    if (node.tag == 0) return true;
    int32_t checked = location;
    if (node.tag == 5) checked = left[location];
    if (node.tag == 6) checked = right[location];
    if (degrees[checked] != node.arity) return false;
    if ((node.tag == 2 || node.tag == 4 || node.tag == 5) &&
        !fits(rows, node.left, left[checked], degrees, left, right)) return false;
    if ((node.tag == 3 || node.tag == 4 || node.tag == 6) &&
        !fits(rows, node.right, right[checked], degrees, left, right)) return false;
    return true;
}
}

// Also exposed for differential audits against the Python navigation.
extern "C" void um_quiz_navigation(const int32_t* intervals, int32_t n,
    int32_t* degrees, int32_t* left, int32_t* right) {
    Box{intervals,n}.navigation(degrees,left,right);
}

// All arrays are constructed and checked by quiz-search.py. Quizzes and roots
// retain their Python order, including the two passes for ordinary/inner roots.
extern "C" int32_t um_quiz_search(const Row* rows, const int32_t* offsets,
    const int32_t* roots, int32_t count, const int32_t* intervals, int32_t n,
    int32_t* selected_roots) {
    constexpr int32_t max_n=14;
    if (n<2 || n>max_n) return -1;
    const Box box{intervals,n};
    int32_t degrees[20*max_n], left[20*max_n], right[20*max_n];
    box.navigation(degrees,left,right);
    // Four ordinary pairs and at most ten directed inner pairs per sector.
    int32_t pairs[28*max_n], pair_count=0;
    auto add=[&](int32_t a, int32_t ai, int32_t b, int32_t bi) {
        pairs[2*pair_count]=box.location(a,ai);pairs[2*pair_count+1]=box.location(b,bi);
        ++pair_count;
    };
    for (int32_t i=0;i<n;++i) {
        add(3,i,5,i);add(5,i,3,i);add(1,i,2,i+1);add(2,i+1,1,i);
    }
    const int32_t first_pass=pair_count;
    for (int32_t i=0;i<n;++i) {
        const int32_t d=box.arity(i-1,0);
        if (5<=d && d<=8) for (int32_t j=2;j<d-1;++j) {
            const int32_t a=j+13,b=j==d-2 ? 4 : j+9;
            add(a,i,b,i);add(b,i,a,i);
        }
    }
    int32_t begin = 0;
    for (int pass = 0; pass < 2; ++pass) {
        const int32_t end = pass == 0 ? first_pass : pair_count;
        for (int32_t i = 0; i < count; ++i) {
            const Row* quiz = rows + offsets[i];
            const int32_t a = roots[2*i], b = roots[2*i+1];
            for (int32_t j = begin; j < end; ++j) {
                const int32_t x = pairs[2*j], y = pairs[2*j+1];
                if (!degrees[x] || !degrees[y]) continue;
                if (degrees[x] != quiz[a].arity || degrees[y] != quiz[b].arity) continue;
                if (fits(quiz, a, x, degrees, left, right) &&
                    fits(quiz, b, y, degrees, left, right)) {
                    selected_roots[0]=x;selected_roots[1]=y;
                    return i;
                }
            }
        }
        begin = end;
    }
    return -1;
}
