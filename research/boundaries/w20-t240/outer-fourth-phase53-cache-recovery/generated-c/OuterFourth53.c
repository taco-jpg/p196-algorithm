// Lean compiler output
// Module: P196.W20ScalarT240.OuterFourth53
// Imports: Init P196.W20ScalarT240.OuterFourth53Finite P196.W20ScalarT240.OuterThird53Ports P196.W20ScalarT240.OuterJoint53To61 P196.W20ScalarT240.PrefixPhysical
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_P196_W20ScalarT240_OuterFourth53Finite(uint8_t builtin, lean_object*);
lean_object* initialize_P196_W20ScalarT240_OuterThird53Ports(uint8_t builtin, lean_object*);
lean_object* initialize_P196_W20ScalarT240_OuterJoint53To61(uint8_t builtin, lean_object*);
lean_object* initialize_P196_W20ScalarT240_PrefixPhysical(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_P196_W20ScalarT240_OuterFourth53(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_W20ScalarT240_OuterFourth53Finite(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_W20ScalarT240_OuterThird53Ports(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_W20ScalarT240_OuterJoint53To61(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_W20ScalarT240_PrefixPhysical(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
