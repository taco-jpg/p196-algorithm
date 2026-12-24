// Lean compiler output
// Module: P196.W20ScalarT240.OuterFourth53Finite
// Imports: Init P196.W20ScalarT240.OuterThird51Finite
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
LEAN_EXPORT uint8_t l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_boundaryBitsB(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_sixFourthB___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next54(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next55(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next54___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_W20ScalarT240_OuterThird51_prefixNext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next55___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_sixFourthB(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_twoPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_twoPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_boundaryBitsB___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next54(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_4 = lean_nat_add(x_2, x_1);
x_5 = lean_unsigned_to_nat(10u);
x_6 = lean_nat_mod(x_4, x_5);
lean_dec(x_4);
x_7 = lean_nat_add(x_2, x_3);
x_8 = lean_nat_mod(x_7, x_5);
lean_dec(x_7);
x_9 = lean_nat_add(x_6, x_8);
lean_dec(x_8);
lean_dec(x_6);
return x_9;
}
}
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next54___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_W20ScalarT240_OuterFourth53_next54(x_1, x_2, x_3);
lean_dec(x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next55(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_5 = l_W20ScalarT240_OuterFourth53_next54(x_1, x_2, x_3);
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_add(x_5, x_6);
x_8 = lean_unsigned_to_nat(10u);
x_9 = lean_nat_mod(x_7, x_8);
lean_dec(x_7);
x_10 = lean_unsigned_to_nat(4u);
x_11 = lean_nat_add(x_9, x_10);
lean_dec(x_9);
x_12 = lean_nat_add(x_5, x_4);
lean_dec(x_5);
x_13 = lean_nat_div(x_12, x_8);
lean_dec(x_12);
x_14 = lean_nat_add(x_11, x_13);
lean_dec(x_13);
lean_dec(x_11);
return x_14;
}
}
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_next55___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_W20ScalarT240_OuterFourth53_next55(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec(x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_5;
}
}
LEAN_EXPORT uint8_t l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_sixFourthB(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 0)
{
lean_object* x_5; uint8_t x_6; 
x_5 = lean_unsigned_to_nat(11u);
x_6 = lean_nat_dec_eq(x_2, x_5);
if (x_6 == 0)
{
lean_object* x_7; uint8_t x_8; 
x_7 = lean_unsigned_to_nat(12u);
x_8 = lean_nat_dec_eq(x_2, x_7);
if (x_8 == 0)
{
lean_object* x_9; uint8_t x_10; 
x_9 = lean_unsigned_to_nat(13u);
x_10 = lean_nat_dec_eq(x_2, x_9);
if (x_10 == 0)
{
lean_object* x_11; uint8_t x_12; 
x_11 = lean_unsigned_to_nat(16u);
x_12 = lean_nat_dec_eq(x_2, x_11);
if (x_12 == 0)
{
lean_object* x_13; uint8_t x_14; 
x_13 = lean_unsigned_to_nat(17u);
x_14 = lean_nat_dec_eq(x_2, x_13);
if (x_14 == 0)
{
lean_object* x_15; uint8_t x_16; 
x_15 = lean_unsigned_to_nat(18u);
x_16 = lean_nat_dec_eq(x_2, x_15);
return x_16;
}
else
{
uint8_t x_17; 
x_17 = 1;
return x_17;
}
}
else
{
uint8_t x_18; 
x_18 = 1;
return x_18;
}
}
else
{
uint8_t x_19; 
x_19 = 1;
return x_19;
}
}
else
{
uint8_t x_20; 
x_20 = 1;
return x_20;
}
}
else
{
uint8_t x_21; 
x_21 = 1;
return x_21;
}
}
else
{
lean_object* x_22; uint8_t x_23; 
x_22 = lean_unsigned_to_nat(12u);
x_23 = lean_nat_dec_eq(x_2, x_22);
if (x_23 == 0)
{
lean_object* x_24; uint8_t x_25; 
x_24 = lean_unsigned_to_nat(13u);
x_25 = lean_nat_dec_eq(x_2, x_24);
if (x_25 == 0)
{
lean_object* x_26; uint8_t x_27; 
x_26 = lean_unsigned_to_nat(14u);
x_27 = lean_nat_dec_eq(x_2, x_26);
if (x_27 == 0)
{
lean_object* x_28; uint8_t x_29; 
x_28 = lean_unsigned_to_nat(16u);
x_29 = lean_nat_dec_eq(x_2, x_28);
if (x_29 == 0)
{
lean_object* x_30; uint8_t x_31; 
x_30 = lean_unsigned_to_nat(17u);
x_31 = lean_nat_dec_eq(x_2, x_30);
if (x_31 == 0)
{
lean_object* x_32; uint8_t x_33; 
x_32 = lean_unsigned_to_nat(18u);
x_33 = lean_nat_dec_eq(x_2, x_32);
return x_33;
}
else
{
uint8_t x_34; 
x_34 = 1;
return x_34;
}
}
else
{
uint8_t x_35; 
x_35 = 1;
return x_35;
}
}
else
{
uint8_t x_36; 
x_36 = 1;
return x_36;
}
}
else
{
uint8_t x_37; 
x_37 = 1;
return x_37;
}
}
else
{
uint8_t x_38; 
x_38 = 1;
return x_38;
}
}
}
}
LEAN_EXPORT lean_object* l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_sixFourthB___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; lean_object* x_4; 
x_3 = l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_sixFourthB(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
x_4 = lean_box(x_3);
return x_4;
}
}
LEAN_EXPORT uint8_t l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_boundaryBitsB(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_16; uint8_t x_17; lean_object* x_18; 
x_16 = lean_unsigned_to_nat(0u);
x_17 = lean_nat_dec_eq(x_1, x_16);
if (x_17 == 0)
{
lean_object* x_30; 
x_30 = lean_box(0);
x_18 = x_30;
goto block_29;
}
else
{
lean_object* x_31; uint8_t x_32; 
x_31 = lean_unsigned_to_nat(14u);
x_32 = lean_nat_dec_eq(x_2, x_31);
if (x_32 == 0)
{
lean_object* x_33; 
x_33 = lean_box(0);
x_18 = x_33;
goto block_29;
}
else
{
uint8_t x_34; 
x_34 = lean_nat_dec_eq(x_3, x_16);
if (x_34 == 0)
{
uint8_t x_35; 
x_35 = 0;
return x_35;
}
else
{
lean_object* x_36; 
x_36 = lean_box(0);
x_18 = x_36;
goto block_29;
}
}
}
block_15:
{
lean_object* x_6; uint8_t x_7; 
lean_dec(x_5);
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_dec_eq(x_1, x_6);
if (x_7 == 0)
{
uint8_t x_8; 
x_8 = 1;
return x_8;
}
else
{
lean_object* x_9; uint8_t x_10; 
x_9 = lean_unsigned_to_nat(11u);
x_10 = lean_nat_dec_eq(x_2, x_9);
if (x_10 == 0)
{
uint8_t x_11; 
x_11 = 1;
return x_11;
}
else
{
uint8_t x_12; 
x_12 = lean_nat_dec_eq(x_3, x_6);
if (x_12 == 0)
{
uint8_t x_13; 
x_13 = 0;
return x_13;
}
else
{
uint8_t x_14; 
x_14 = lean_nat_dec_eq(x_4, x_6);
return x_14;
}
}
}
}
block_29:
{
lean_dec(x_18);
if (x_17 == 0)
{
lean_object* x_19; 
x_19 = lean_box(0);
x_5 = x_19;
goto block_15;
}
else
{
lean_object* x_20; uint8_t x_21; 
x_20 = lean_unsigned_to_nat(16u);
x_21 = lean_nat_dec_eq(x_2, x_20);
if (x_21 == 0)
{
lean_object* x_22; 
x_22 = lean_box(0);
x_5 = x_22;
goto block_15;
}
else
{
lean_object* x_23; uint8_t x_24; 
x_23 = lean_unsigned_to_nat(1u);
x_24 = lean_nat_dec_eq(x_3, x_23);
if (x_24 == 0)
{
uint8_t x_25; 
x_25 = 0;
return x_25;
}
else
{
uint8_t x_26; 
x_26 = lean_nat_dec_eq(x_4, x_23);
if (x_26 == 0)
{
uint8_t x_27; 
x_27 = 0;
return x_27;
}
else
{
lean_object* x_28; 
x_28 = lean_box(0);
x_5 = x_28;
goto block_15;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_boundaryBitsB___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
uint8_t x_5; lean_object* x_6; 
x_5 = l___private_P196_W20ScalarT240_OuterFourth53Finite_0__W20ScalarT240_OuterFourth53_boundaryBitsB(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec(x_3);
lean_dec(x_2);
lean_dec(x_1);
x_6 = lean_box(x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_twoPrefix(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; 
x_6 = lean_unsigned_to_nat(54u);
x_7 = lean_nat_add(x_6, x_1);
x_8 = lean_unsigned_to_nat(53u);
x_9 = lean_nat_add(x_8, x_1);
x_10 = lean_unsigned_to_nat(4u);
x_11 = lean_nat_mul(x_10, x_2);
x_12 = lean_unsigned_to_nat(10u);
x_13 = lean_nat_add(x_12, x_11);
lean_dec(x_11);
x_14 = lean_nat_mul(x_12, x_2);
x_15 = lean_unsigned_to_nat(6u);
x_16 = lean_nat_add(x_15, x_14);
lean_dec(x_14);
x_17 = lean_box(0);
x_18 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_18, 0, x_3);
lean_ctor_set(x_18, 1, x_17);
x_19 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_19, 0, x_16);
lean_ctor_set(x_19, 1, x_18);
x_20 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_20, 0, x_13);
lean_ctor_set(x_20, 1, x_19);
x_21 = lean_unsigned_to_nat(12u);
x_22 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_22, 0, x_21);
lean_ctor_set(x_22, 1, x_20);
x_23 = l_W20ScalarT240_OuterThird51_prefixNext(x_9, x_22, x_4);
lean_dec(x_9);
x_24 = l_W20ScalarT240_OuterThird51_prefixNext(x_7, x_23, x_5);
lean_dec(x_7);
return x_24;
}
}
LEAN_EXPORT lean_object* l_W20ScalarT240_OuterFourth53_twoPrefix___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_W20ScalarT240_OuterFourth53_twoPrefix(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_2);
lean_dec(x_1);
return x_6;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_P196_W20ScalarT240_OuterThird51Finite(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_P196_W20ScalarT240_OuterFourth53Finite(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_P196_W20ScalarT240_OuterThird51Finite(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
