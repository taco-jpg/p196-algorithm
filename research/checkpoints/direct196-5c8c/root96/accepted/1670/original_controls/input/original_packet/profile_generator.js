function profile(p){
 const [a,b,c]=p.out,[A,B,C]=p.src;
 const mid=p.secondZero?`  obtain ⟨B${B},y0,lowB⟩ :=
    Actual196TwoFourteenOuterOneZero.zero_zero_ports B y hB hy hy1 hv1
  rw [lowB,y0] at tail1
`:`  obtain ⟨bf,yf,lowB⟩ := nongrowing_inverse_unique ${b} B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have B${B} : B=${B} := by simpa using bf
  have y1 : y=1 := by simpa using yf
  rw [lowB,y1] at tail1
`;
 const last=c===0?`  have C${C} : C=${C} := zero_high_one_source C z hC hz hy2 hv2
`:`  obtain ⟨cf,_zf,_lowC⟩ := nongrowing_inverse_unique ${c} C 0 ${p.thirdHigh} z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have C${C} : C=${C} := by simpa using cf
`;
 return `private theorem ${p.name}
    (s : List Nat) (h : NoOverflow [${p.out}] s 0 0) :
    s=[${p.src}] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨af,xf,lowA⟩ := nongrowing_inverse_unique ${a} A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A${A} : A=${A} := by simpa using af
  have x0 : x=0 := by simpa using xf
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
${mid}  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
${last}  cases tail2
  rw [hs0,hs1,hs2,A${A},B${B},C${C}]

`;
}
