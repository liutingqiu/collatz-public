import CollatzResearch.ShiftTwo

/-!
More infinite subfamilies of `oddShift = 2` that drop in a fixed number of
shortcut steps. These are the residue classes of `b` in `n = 32 * b + 27`
(`t = 4 * b + 3`) whose parity sequence is determined and ends strictly below `n`.

`t ≡ 3 [MOD 4]` is not finished. Classes not listed here stay open.
-/

namespace CollatzResearch

/-- `b ≡ 1 [MOD 4]`: `OOEOOEE` reaches `81 * k + 38` < `128 * k + 59`. -/
theorem shift_two_b4_1_descends (k : Nat) :
    iter step 7 (128 * k + 59) < 128 * k + 59 := by
  have hform1 : 128 * k + 59 = 2 * (64 * k + 29) + 1 := by omega
  have ho1 : (128 * k + 59) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (64 * k + 29)
  have h1 : step (128 * k + 59) = 192 * k + 89 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 192 * k + 89 = 2 * (96 * k + 44) + 1 := by omega
  have ho2 : (192 * k + 89) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (96 * k + 44)
  have h2 : step (192 * k + 89) = 288 * k + 134 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 288 * k + 134 = 2 * (144 * k + 67) := by omega
  have he3 : (288 * k + 134) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (144 * k + 67)
  have h3 : step (288 * k + 134) = 144 * k + 67 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 144 * k + 67 = 2 * (72 * k + 33) + 1 := by omega
  have ho4 : (144 * k + 67) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (72 * k + 33)
  have h4 : step (144 * k + 67) = 216 * k + 101 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 216 * k + 101 = 2 * (108 * k + 50) + 1 := by omega
  have ho5 : (216 * k + 101) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (108 * k + 50)
  have h5 : step (216 * k + 101) = 324 * k + 152 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 324 * k + 152 = 2 * (162 * k + 76) := by omega
  have he6 : (324 * k + 152) % 2 = 0 := by
    rw [hform6]
    exact two_mul_mod_two (162 * k + 76)
  have h6 : step (324 * k + 152) = 162 * k + 76 := by
    apply step_of_even_double
    · exact he6
    · omega
  have hform7 : 162 * k + 76 = 2 * (81 * k + 38) := by omega
  have he7 : (162 * k + 76) % 2 = 0 := by
    rw [hform7]
    exact two_mul_mod_two (81 * k + 38)
  have h7 : step (162 * k + 76) = 81 * k + 38 := by
    apply step_of_even_double
    · exact he7
    · omega
  have hiter : iter step 7 (128 * k + 59) = 81 * k + 38 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7]
  rw [hiter]
  omega

/-- `b ≡ 6 [MOD 8]`: `OOEOOOEE` reaches `243 * k + 209` < `256 * k + 219`. -/
theorem shift_two_b8_6_descends (k : Nat) :
    iter step 8 (256 * k + 219) < 256 * k + 219 := by
  have hform1 : 256 * k + 219 = 2 * (128 * k + 109) + 1 := by omega
  have ho1 : (256 * k + 219) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (128 * k + 109)
  have h1 : step (256 * k + 219) = 384 * k + 329 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 384 * k + 329 = 2 * (192 * k + 164) + 1 := by omega
  have ho2 : (384 * k + 329) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (192 * k + 164)
  have h2 : step (384 * k + 329) = 576 * k + 494 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 576 * k + 494 = 2 * (288 * k + 247) := by omega
  have he3 : (576 * k + 494) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (288 * k + 247)
  have h3 : step (576 * k + 494) = 288 * k + 247 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 288 * k + 247 = 2 * (144 * k + 123) + 1 := by omega
  have ho4 : (288 * k + 247) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (144 * k + 123)
  have h4 : step (288 * k + 247) = 432 * k + 371 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 432 * k + 371 = 2 * (216 * k + 185) + 1 := by omega
  have ho5 : (432 * k + 371) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (216 * k + 185)
  have h5 : step (432 * k + 371) = 648 * k + 557 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 648 * k + 557 = 2 * (324 * k + 278) + 1 := by omega
  have ho6 : (648 * k + 557) % 2 = 1 := by
    rw [hform6]
    exact two_mul_add_one_mod_two (324 * k + 278)
  have h6 : step (648 * k + 557) = 972 * k + 836 := by
    apply step_of_odd_double
    · exact ho6
    · omega
  have hform7 : 972 * k + 836 = 2 * (486 * k + 418) := by omega
  have he7 : (972 * k + 836) % 2 = 0 := by
    rw [hform7]
    exact two_mul_mod_two (486 * k + 418)
  have h7 : step (972 * k + 836) = 486 * k + 418 := by
    apply step_of_even_double
    · exact he7
    · omega
  have hform8 : 486 * k + 418 = 2 * (243 * k + 209) := by omega
  have he8 : (486 * k + 418) % 2 = 0 := by
    rw [hform8]
    exact two_mul_mod_two (243 * k + 209)
  have h8 : step (486 * k + 418) = 243 * k + 209 := by
    apply step_of_even_double
    · exact he8
    · omega
  have hiter : iter step 8 (256 * k + 219) = 243 * k + 209 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rw [hiter]
  omega

/-- `b ≡ 3 [MOD 8]`: `OOEOOEOE` reaches `243 * k + 118` < `256 * k + 123`. -/
theorem shift_two_b8_3_descends (k : Nat) :
    iter step 8 (256 * k + 123) < 256 * k + 123 := by
  have hform1 : 256 * k + 123 = 2 * (128 * k + 61) + 1 := by omega
  have ho1 : (256 * k + 123) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (128 * k + 61)
  have h1 : step (256 * k + 123) = 384 * k + 185 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 384 * k + 185 = 2 * (192 * k + 92) + 1 := by omega
  have ho2 : (384 * k + 185) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (192 * k + 92)
  have h2 : step (384 * k + 185) = 576 * k + 278 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 576 * k + 278 = 2 * (288 * k + 139) := by omega
  have he3 : (576 * k + 278) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (288 * k + 139)
  have h3 : step (576 * k + 278) = 288 * k + 139 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 288 * k + 139 = 2 * (144 * k + 69) + 1 := by omega
  have ho4 : (288 * k + 139) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (144 * k + 69)
  have h4 : step (288 * k + 139) = 432 * k + 209 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 432 * k + 209 = 2 * (216 * k + 104) + 1 := by omega
  have ho5 : (432 * k + 209) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (216 * k + 104)
  have h5 : step (432 * k + 209) = 648 * k + 314 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 648 * k + 314 = 2 * (324 * k + 157) := by omega
  have he6 : (648 * k + 314) % 2 = 0 := by
    rw [hform6]
    exact two_mul_mod_two (324 * k + 157)
  have h6 : step (648 * k + 314) = 324 * k + 157 := by
    apply step_of_even_double
    · exact he6
    · omega
  have hform7 : 324 * k + 157 = 2 * (162 * k + 78) + 1 := by omega
  have ho7 : (324 * k + 157) % 2 = 1 := by
    rw [hform7]
    exact two_mul_add_one_mod_two (162 * k + 78)
  have h7 : step (324 * k + 157) = 486 * k + 236 := by
    apply step_of_odd_double
    · exact ho7
    · omega
  have hform8 : 486 * k + 236 = 2 * (243 * k + 118) := by omega
  have he8 : (486 * k + 236) % 2 = 0 := by
    rw [hform8]
    exact two_mul_mod_two (243 * k + 118)
  have h8 : step (486 * k + 236) = 243 * k + 118 := by
    apply step_of_even_double
    · exact he8
    · omega
  have hiter : iter step 8 (256 * k + 123) = 243 * k + 118 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rw [hiter]
  omega

/-- `b ≡ 28 [MOD 32]`: `OOEOOOOEEE` reaches `729 * k + 658` < `1024 * k + 923`. -/
theorem shift_two_b32_28_descends (k : Nat) :
    iter step 10 (1024 * k + 923) < 1024 * k + 923 := by
  have hform1 : 1024 * k + 923 = 2 * (512 * k + 461) + 1 := by omega
  have ho1 : (1024 * k + 923) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (512 * k + 461)
  have h1 : step (1024 * k + 923) = 1536 * k + 1385 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 1536 * k + 1385 = 2 * (768 * k + 692) + 1 := by omega
  have ho2 : (1536 * k + 1385) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (768 * k + 692)
  have h2 : step (1536 * k + 1385) = 2304 * k + 2078 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 2304 * k + 2078 = 2 * (1152 * k + 1039) := by omega
  have he3 : (2304 * k + 2078) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (1152 * k + 1039)
  have h3 : step (2304 * k + 2078) = 1152 * k + 1039 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 1152 * k + 1039 = 2 * (576 * k + 519) + 1 := by omega
  have ho4 : (1152 * k + 1039) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (576 * k + 519)
  have h4 : step (1152 * k + 1039) = 1728 * k + 1559 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 1728 * k + 1559 = 2 * (864 * k + 779) + 1 := by omega
  have ho5 : (1728 * k + 1559) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (864 * k + 779)
  have h5 : step (1728 * k + 1559) = 2592 * k + 2339 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 2592 * k + 2339 = 2 * (1296 * k + 1169) + 1 := by omega
  have ho6 : (2592 * k + 2339) % 2 = 1 := by
    rw [hform6]
    exact two_mul_add_one_mod_two (1296 * k + 1169)
  have h6 : step (2592 * k + 2339) = 3888 * k + 3509 := by
    apply step_of_odd_double
    · exact ho6
    · omega
  have hform7 : 3888 * k + 3509 = 2 * (1944 * k + 1754) + 1 := by omega
  have ho7 : (3888 * k + 3509) % 2 = 1 := by
    rw [hform7]
    exact two_mul_add_one_mod_two (1944 * k + 1754)
  have h7 : step (3888 * k + 3509) = 5832 * k + 5264 := by
    apply step_of_odd_double
    · exact ho7
    · omega
  have hform8 : 5832 * k + 5264 = 2 * (2916 * k + 2632) := by omega
  have he8 : (5832 * k + 5264) % 2 = 0 := by
    rw [hform8]
    exact two_mul_mod_two (2916 * k + 2632)
  have h8 : step (5832 * k + 5264) = 2916 * k + 2632 := by
    apply step_of_even_double
    · exact he8
    · omega
  have hform9 : 2916 * k + 2632 = 2 * (1458 * k + 1316) := by omega
  have he9 : (2916 * k + 2632) % 2 = 0 := by
    rw [hform9]
    exact two_mul_mod_two (1458 * k + 1316)
  have h9 : step (2916 * k + 2632) = 1458 * k + 1316 := by
    apply step_of_even_double
    · exact he9
    · omega
  have hform10 : 1458 * k + 1316 = 2 * (729 * k + 658) := by omega
  have he10 : (1458 * k + 1316) % 2 = 0 := by
    rw [hform10]
    exact two_mul_mod_two (729 * k + 658)
  have h10 : step (1458 * k + 1316) = 729 * k + 658 := by
    apply step_of_even_double
    · exact he10
    · omega
  have hiter : iter step 10 (1024 * k + 923) = 729 * k + 658 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hiter]
  omega

/-- `b ≡ 10 [MOD 32]`: `OOEOOOEOEE` reaches `729 * k + 248` < `1024 * k + 347`. -/
theorem shift_two_b32_10_descends (k : Nat) :
    iter step 10 (1024 * k + 347) < 1024 * k + 347 := by
  have hform1 : 1024 * k + 347 = 2 * (512 * k + 173) + 1 := by omega
  have ho1 : (1024 * k + 347) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (512 * k + 173)
  have h1 : step (1024 * k + 347) = 1536 * k + 521 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 1536 * k + 521 = 2 * (768 * k + 260) + 1 := by omega
  have ho2 : (1536 * k + 521) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (768 * k + 260)
  have h2 : step (1536 * k + 521) = 2304 * k + 782 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 2304 * k + 782 = 2 * (1152 * k + 391) := by omega
  have he3 : (2304 * k + 782) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (1152 * k + 391)
  have h3 : step (2304 * k + 782) = 1152 * k + 391 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 1152 * k + 391 = 2 * (576 * k + 195) + 1 := by omega
  have ho4 : (1152 * k + 391) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (576 * k + 195)
  have h4 : step (1152 * k + 391) = 1728 * k + 587 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 1728 * k + 587 = 2 * (864 * k + 293) + 1 := by omega
  have ho5 : (1728 * k + 587) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (864 * k + 293)
  have h5 : step (1728 * k + 587) = 2592 * k + 881 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 2592 * k + 881 = 2 * (1296 * k + 440) + 1 := by omega
  have ho6 : (2592 * k + 881) % 2 = 1 := by
    rw [hform6]
    exact two_mul_add_one_mod_two (1296 * k + 440)
  have h6 : step (2592 * k + 881) = 3888 * k + 1322 := by
    apply step_of_odd_double
    · exact ho6
    · omega
  have hform7 : 3888 * k + 1322 = 2 * (1944 * k + 661) := by omega
  have he7 : (3888 * k + 1322) % 2 = 0 := by
    rw [hform7]
    exact two_mul_mod_two (1944 * k + 661)
  have h7 : step (3888 * k + 1322) = 1944 * k + 661 := by
    apply step_of_even_double
    · exact he7
    · omega
  have hform8 : 1944 * k + 661 = 2 * (972 * k + 330) + 1 := by omega
  have ho8 : (1944 * k + 661) % 2 = 1 := by
    rw [hform8]
    exact two_mul_add_one_mod_two (972 * k + 330)
  have h8 : step (1944 * k + 661) = 2916 * k + 992 := by
    apply step_of_odd_double
    · exact ho8
    · omega
  have hform9 : 2916 * k + 992 = 2 * (1458 * k + 496) := by omega
  have he9 : (2916 * k + 992) % 2 = 0 := by
    rw [hform9]
    exact two_mul_mod_two (1458 * k + 496)
  have h9 : step (2916 * k + 992) = 1458 * k + 496 := by
    apply step_of_even_double
    · exact he9
    · omega
  have hform10 : 1458 * k + 496 = 2 * (729 * k + 248) := by omega
  have he10 : (1458 * k + 496) % 2 = 0 := by
    rw [hform10]
    exact two_mul_mod_two (729 * k + 248)
  have h10 : step (1458 * k + 496) = 729 * k + 248 := by
    apply step_of_even_double
    · exact he10
    · omega
  have hiter : iter step 10 (1024 * k + 347) = 729 * k + 248 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hiter]
  omega

/-- `b ≡ 15 [MOD 32]`: `OOEOOEOOEE` reaches `729 * k + 362` < `1024 * k + 507`. -/
theorem shift_two_b32_15_descends (k : Nat) :
    iter step 10 (1024 * k + 507) < 1024 * k + 507 := by
  have hform1 : 1024 * k + 507 = 2 * (512 * k + 253) + 1 := by omega
  have ho1 : (1024 * k + 507) % 2 = 1 := by
    rw [hform1]
    exact two_mul_add_one_mod_two (512 * k + 253)
  have h1 : step (1024 * k + 507) = 1536 * k + 761 := by
    apply step_of_odd_double
    · exact ho1
    · omega
  have hform2 : 1536 * k + 761 = 2 * (768 * k + 380) + 1 := by omega
  have ho2 : (1536 * k + 761) % 2 = 1 := by
    rw [hform2]
    exact two_mul_add_one_mod_two (768 * k + 380)
  have h2 : step (1536 * k + 761) = 2304 * k + 1142 := by
    apply step_of_odd_double
    · exact ho2
    · omega
  have hform3 : 2304 * k + 1142 = 2 * (1152 * k + 571) := by omega
  have he3 : (2304 * k + 1142) % 2 = 0 := by
    rw [hform3]
    exact two_mul_mod_two (1152 * k + 571)
  have h3 : step (2304 * k + 1142) = 1152 * k + 571 := by
    apply step_of_even_double
    · exact he3
    · omega
  have hform4 : 1152 * k + 571 = 2 * (576 * k + 285) + 1 := by omega
  have ho4 : (1152 * k + 571) % 2 = 1 := by
    rw [hform4]
    exact two_mul_add_one_mod_two (576 * k + 285)
  have h4 : step (1152 * k + 571) = 1728 * k + 857 := by
    apply step_of_odd_double
    · exact ho4
    · omega
  have hform5 : 1728 * k + 857 = 2 * (864 * k + 428) + 1 := by omega
  have ho5 : (1728 * k + 857) % 2 = 1 := by
    rw [hform5]
    exact two_mul_add_one_mod_two (864 * k + 428)
  have h5 : step (1728 * k + 857) = 2592 * k + 1286 := by
    apply step_of_odd_double
    · exact ho5
    · omega
  have hform6 : 2592 * k + 1286 = 2 * (1296 * k + 643) := by omega
  have he6 : (2592 * k + 1286) % 2 = 0 := by
    rw [hform6]
    exact two_mul_mod_two (1296 * k + 643)
  have h6 : step (2592 * k + 1286) = 1296 * k + 643 := by
    apply step_of_even_double
    · exact he6
    · omega
  have hform7 : 1296 * k + 643 = 2 * (648 * k + 321) + 1 := by omega
  have ho7 : (1296 * k + 643) % 2 = 1 := by
    rw [hform7]
    exact two_mul_add_one_mod_two (648 * k + 321)
  have h7 : step (1296 * k + 643) = 1944 * k + 965 := by
    apply step_of_odd_double
    · exact ho7
    · omega
  have hform8 : 1944 * k + 965 = 2 * (972 * k + 482) + 1 := by omega
  have ho8 : (1944 * k + 965) % 2 = 1 := by
    rw [hform8]
    exact two_mul_add_one_mod_two (972 * k + 482)
  have h8 : step (1944 * k + 965) = 2916 * k + 1448 := by
    apply step_of_odd_double
    · exact ho8
    · omega
  have hform9 : 2916 * k + 1448 = 2 * (1458 * k + 724) := by omega
  have he9 : (2916 * k + 1448) % 2 = 0 := by
    rw [hform9]
    exact two_mul_mod_two (1458 * k + 724)
  have h9 : step (2916 * k + 1448) = 1458 * k + 724 := by
    apply step_of_even_double
    · exact he9
    · omega
  have hform10 : 1458 * k + 724 = 2 * (729 * k + 362) := by omega
  have he10 : (1458 * k + 724) % 2 = 0 := by
    rw [hform10]
    exact two_mul_mod_two (729 * k + 362)
  have h10 : step (1458 * k + 724) = 729 * k + 362 := by
    apply step_of_even_double
    · exact he10
    · omega
  have hiter : iter step 10 (1024 * k + 507) = 729 * k + 362 := by
    simp only [iter]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hiter]
  omega

theorem shift_two_t_mod_sixteen_seven (t : Nat) (ht : t % 16 = 7) :
    ∃ j : Nat, iter step j (8 * t + 3) < 8 * t + 3 := by
  have hdiv : 16 * (t / 16) + t % 16 = t := Nat.div_add_mod t 16
  let k : Nat := t / 16
  have ht16 : t = 16 * k + 7 := by
    rw [ht] at hdiv
    simpa [k] using hdiv.symm
  have hn : 8 * t + 3 = 128 * k + 59 := by
    rw [ht16]
    omega
  refine ⟨7, ?_⟩
  simpa [hn] using shift_two_b4_1_descends k

end CollatzResearch
