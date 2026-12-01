"""One reproducible option set for standalone and integrated signed bounds.

Selecting algorithms changes neither the obligation nor the trust boundary.
Missing evidence fails; this profile enables no legacy fallback.
"""
import os

SIGNED_FLAGS=('LAZY_BOXES','RESIDUAL_COUNTS','SYMBOLIC_STATES','SPARSE_MATCHES',
    'SHARED_EMPTY_CONSTRAINTS','SKIP_CONSTRAINT_RUNS','EXCLUDED_TARGETS',
    'INTERVAL_FACTS','QUIZ_KEYS','PREDICATE_GUARDS','RUN_BOXES','ROOT_FACTS',
    'BLOCK_PRUNING','MODEL_GEOMETRY','REFLEXIVE_BOXES','PARAMETRIC_COUNTS',
    'ROOT_CREDIT','SPARSE_SUBSETS','SIGNED_COUNTS','GUARDED_SCALAR')


def signed_environment(base=None,*,integrated=False,native_only=False):
    # Reset experimental controls so a caller's comparison/legacy switches do
    # not silently change the selected profile. Preserve an explicit budget.
    old=os.environ if base is None else base
    retained={'MM4CT_'+k for k in ('KERNEL_CALL_BUDGET','PROOF_SECONDS',
              'PROOF_MEMORY_MIB','PROOF_SLOTS','TEST_REPORT','WORKSPACE_MIB',
              'COLLECT_TEMPORARIES','KEEP_COLOR_STATE','TRACE_COMPONENTS','NATIVE_DEPTH_LIMIT','EAGER_BATCH','STOP_AFTER_CHECKPOINT')}
    env={k:v for k,v in old.items() if not k.startswith('MM4CT_') or k in retained}
    env.update({'MM4CT_'+k:'1' for k in SIGNED_FLAGS})
    if integrated:env['MM4CT_SEMANTIC_BOUNDS']='1'
    if native_only:env['MM4CT_STRICT_NATIVE']='1'
    return env
