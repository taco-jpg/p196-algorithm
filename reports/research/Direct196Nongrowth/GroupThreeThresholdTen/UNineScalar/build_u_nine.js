function buildUNine(input) {
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const build=new Function(input.moduleBuilder+";return buildActualPortModule;")();
 U.exactPin(input.parent.raw,input.parent.pin,"precenter parent");
 U.exactPin(input.foundation.raw,input.foundation.pin,"Foundation");
 const helpers=["back_bit","back_step","back_high","back_small","growing_balance","nongrowing_balance"].map(n=>U.decl(input.parent.raw,n).replace(/\/-[\s\S]*?-\//g,"").trim()).join("\n\n");
 const u=[2,15,11,3,14,8,6,9,12],r=[5,11,3,8,8,17,13,9],q=[11,2,7,16,17,15,7];
 const low=a=>{const b=[0];for(const v of a)b.push(Math.floor((v+b[b.length-1])/10));return b;};
 const back=(a,z)=>{const b=Array(a.length+1);b[a.length]=z;for(let i=a.length-1;i>=0;i--)b[i]=Math.floor((a[i]+b[i+1])/10);return b;};
 const ul=low(u),ub=back(u,0),rl=low(r),rb=back(r,0),ql=low(q);
 const at=(n,k)=>"["+Array.from({length:k},(_,i)=>n+" "+i).join(", ")+"]",lit=a=>"["+a.join(", ")+"]";
 const lines=[],add=(...s)=>lines.push(...s);
 add("theorem u_nine_prefix_forces_thirteen",
 "    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L)",
 "    (hp : "+at("u",9)+" = "+lit(u)+") :",
 "    let r := nextColumns u L","    let q := nextColumns r L",
 "    carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧",
 "    carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧",
 "    carry q L = 1 ∧ nextWidth q L = L + 1 ∧",
 "    "+at("q",7)+" = "+lit(q)+" ∧ nextColumns q L 6 = 13 := by",
 "  let r := nextColumns u L","  let q := nextColumns r L");
 for(let i=0;i<9;i++)add("  have hu"+i+" : u "+i+" = "+u[i]+" := by",
 "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp","    exact he");
 const lows=(n,a,b)=>{
  add("  have h"+n+"l0 : carry "+n+" 0 = 0 := rfl");
  for(let i=0;i<a.length;i++)add("  have h"+n+"l"+(i+1)+" : carry "+n+" "+(i+1)+" = "+b[i+1]+" := by",
  "    change ("+n+" "+i+" + carry "+n+" "+i+") / 10 = "+b[i+1],"    rw [h"+n+i+", h"+n+"l"+i+"]");
 };
 const backs=(n,b)=>{for(let i=7;i>=0;i--)add("  have h"+n+"b"+i+" : backCarry "+n+" L "+i+" = "+b[i]+" := by",
  "    have he := back_step "+n+" L "+i+" h"+n+" (by omega)",
  "    rw [h"+n+i+", h"+n+"b"+(i+1)+"] at he","    exact he");};
 const ng=(n,next)=>{
  add("  have h"+n+"ng : carry "+n+" L = 0 := by","    simpa only [backCarry, Nat.sub_zero] using h"+n+"b0",
  "  have hw"+n+" : nextWidth "+n+" L = L := by","    unfold nextWidth","    exact if_pos h"+n+"ng",
  "  have h"+next+" : Admissible L "+next+" := by",
  "    have he := NormalizationBridge.admissible_next "+n+" L h"+n,"    rw [hw"+n+"] at he","    exact he");
 };
 const emit=(n,next,a)=>{for(let i=0;i<a.length;i++)add("  have h"+next+i+" : "+next+" "+i+" = "+a[i]+" := by",
 "    have he := nongrowing_balance "+n+" L "+i+" h"+n+" (by omega) h"+n+"ng",
 "    change "+next+" "+i+" + 10 * (carry "+n+" "+(i+1)+" + backCarry "+n+" L "+i+") =",
 "      2 * "+n+" "+i+" + carry "+n+" "+i+" + backCarry "+n+" L "+(i+1)+" at he",
 "    rw [h"+n+i+", h"+n+"l"+(i+1)+", h"+n+"b"+i+", h"+n+"l"+i+", h"+n+"b"+(i+1)+"] at he","    omega");};
 lows("u",u,ul);
 add("  have hub8 : backCarry u L 8 = 1 :=",
 "    back_high u L 8 hu (by omega) (by omega)");
 backs("u",ub);ng("u","r");emit("u","r",r);
 add("  have hr8 : r 8 = 4 + backCarry u L 9 := by",
 "    have he := nongrowing_balance u L 8 hu (by omega) hung",
 "    change r 8 + 10 * (carry u 9 + backCarry u L 8) =",
 "      2 * u 8 + carry u 8 + backCarry u L 9 at he",
 "    rw [hu8, hul9, hub8, hul8] at he","    omega",
 "  have hub9 := back_bit u L 9 hu",
 "  have hr8Small : r 8 ≤ 8 := by omega",
 "  have hrb8 : backCarry r L 8 = 0 :=",
 "    back_small r L 8 hr (by omega) hr8Small");
 lows("r",r,rl);backs("r",rb);ng("r","q");emit("r","q",q);lows("q",q,ql);
 add("  have hqb6 : backCarry q L 6 = 0 :=",
 "    back_small q L 6 hq (by omega) (by omega)",
 "  have hqb5 : backCarry q L 5 = 1 :=",
 "    back_high q L 5 hq (by omega) (by omega)",
 "  have hqg : carry q L = 1 :=",
 "    OverflowNormalizationNine.outer_large_overflow q L hq (by omega)",
 "  have hwq : nextWidth q L = L + 1 := by",
 "    unfold nextWidth","    exact if_neg (by omega)",
 "  have hs6 : nextColumns q L 6 = 13 := by",
 "    have he := growing_balance q L 6 hq (by omega) (by omega) hqg",
 "    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =",
 "      q 6 + q 5 + carry q 6 + backCarry q L 6 at he",
 "    rw [hq6, hq5, hql7, hqb5, hql6, hqb6] at he","    omega",
 "  exact ⟨hung, hwu, hr, hrng, hwr, hq, hqg, hwq,",
 "    by rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6], hs6⟩");
 const moduleInput={schema:"p196-u-nine-scalar-construction-v1",engine:input.engine,parser:input.parser,
 module:"P196.Direct196Nongrowth.GroupThreeUNineFuture",imports:["P196.Foundations.LychrelDigitSums"],
 opens:"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",
 endpoints:[{name:"u_nine_prefix_forces_thirteen",arity:5,declaration:helpers+"\n\n"+lines.join("\n")}],
 dependencies:[{role:"Foundation",...input.foundation},{role:"literal primitive helper source",...input.parent}],
 note:"Arbitrary admissible U with nine fixed outer columns. The reflected carry at9 remains arbitrary. Scalar relations yield SAME Q prefix7 and next-column6=13. Source only; native elaboration pending."};
 return {...build(moduleInput),moduleInput:U.json(moduleInput),trace:U.json({schema:"p196-u-nine-scalar-trace-v1",status:"DATA_ONLY",u,ul,ub_prefix:ub.slice(0,9),r,r8:"4 + backCarry u L 9",rl,rb,q,ql,qb6:0,qb5:1,s6:13})};
}