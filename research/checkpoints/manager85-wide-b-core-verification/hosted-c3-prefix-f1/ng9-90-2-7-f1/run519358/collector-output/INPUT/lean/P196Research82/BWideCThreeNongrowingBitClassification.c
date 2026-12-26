// Lean compiler output
// Module: P196Research82.BWideCThreeNongrowingBitClassification
// Imports: Init P196Research82.BWideCThreeNongrowingFourteenFirstBit P196Research82.BWideCThreeNongrowingZeroOne P196Research82.BWideCThreeNongrowingZeroZeroOne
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
lean_object* initialize_P196Research82_BWideCThreeNongrowingFourteenFirstBit(uint8_t builtin, lean_object*);
lean_object* initialize_P196Research82_BWideCThreeNongrowingZeroOne(uint8_t builtin, lean_object*);
lean_object* initialize_P196Research82_BWideCThreeNongrowingZeroZeroOne(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_P196Research82_BWideCThreeNongrowingBitClassification(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196Research82_BWideCThreeNongrowingFourteenFirstBit(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196Research82_BWideCThreeNongrowingZeroOne(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196Research82_BWideCThreeNongrowingZeroZeroOne(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
