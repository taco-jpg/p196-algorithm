// Lean compiler output
// Module: P196.Agent119EightFamilies.TemporalResidues
// Imports: Init P196.Foundations.LychrelDigitSums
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
LEAN_EXPORT lean_object* l_Agent423_TemporalResidues_phase196___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Agent423_TemporalResidues_phase196(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Agent423_TemporalResidues_phase196(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; uint8_t x_5; 
x_2 = lean_unsigned_to_nat(6u);
x_3 = lean_nat_mod(x_1, x_2);
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_3, x_4);
if (x_5 == 0)
{
lean_object* x_6; uint8_t x_7; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_dec_eq(x_3, x_6);
if (x_7 == 0)
{
lean_object* x_8; uint8_t x_9; 
x_8 = lean_unsigned_to_nat(2u);
x_9 = lean_nat_dec_eq(x_3, x_8);
if (x_9 == 0)
{
lean_object* x_10; uint8_t x_11; 
x_10 = lean_unsigned_to_nat(3u);
x_11 = lean_nat_dec_eq(x_3, x_10);
if (x_11 == 0)
{
lean_object* x_12; uint8_t x_13; 
x_12 = lean_unsigned_to_nat(4u);
x_13 = lean_nat_dec_eq(x_3, x_12);
lean_dec(x_3);
if (x_13 == 0)
{
lean_object* x_14; 
x_14 = lean_unsigned_to_nat(44u);
return x_14;
}
else
{
lean_object* x_15; 
x_15 = lean_unsigned_to_nat(22u);
return x_15;
}
}
else
{
lean_object* x_16; 
lean_dec(x_3);
x_16 = lean_unsigned_to_nat(11u);
return x_16;
}
}
else
{
lean_object* x_17; 
lean_dec(x_3);
x_17 = lean_unsigned_to_nat(55u);
return x_17;
}
}
else
{
lean_object* x_18; 
lean_dec(x_3);
x_18 = lean_unsigned_to_nat(77u);
return x_18;
}
}
else
{
lean_object* x_19; 
lean_dec(x_3);
x_19 = lean_unsigned_to_nat(88u);
return x_19;
}
}
}
LEAN_EXPORT lean_object* l_Agent423_TemporalResidues_phase196___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Agent423_TemporalResidues_phase196(x_1);
lean_dec(x_1);
return x_2;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_P196_Foundations_LychrelDigitSums(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_P196_Agent119EightFamilies_TemporalResidues(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_Foundations_LychrelDigitSums(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
