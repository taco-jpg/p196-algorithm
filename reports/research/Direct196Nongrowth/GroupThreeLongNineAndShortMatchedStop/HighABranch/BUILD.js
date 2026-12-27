function buildAHigh(input){
 const{H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const build=new Function(input.moduleBuilder+";return buildActualPortModule;")();
 U.exactPin(input.primitives.raw,input.primitives.pin,"primitive source");
 U.exactPin(input.foundation.raw,input.foundation.pin,"Foundation");
 const names=["back_bit","back_step","back_high","back_small","growing_balance","nongrowing_balance"];
 const helpers=names.map(n=>U.decl(input.primitives.raw,n).replace(/\/-[\s\S]*?-\//g,"").trim()).join("\n\n");
 const vec=(s,n)=>"["+Array.from({length:n},(_,i)=>s+" "+i).join(", ")+"]",lit=a=>"["+a.join(", ")+"]";
 const specs=[
 {n:"F",a:[18,16,13,5,17,6,9,9,9,9,9,9,9],seed:13,bit:1,out:13},
 {n:"A",a:[9,16,11,9,13,14,16,9,9,9,9,9,9],seed:13,bit:1,out:13},
 {n:"E",a:[10,6,9,2,4,9,12,7,0,0,0,0,0],seed:12,bit:0,out:13},
 {n:"D",a:[1,7,15,11,6,14,2,10,7,0,0,0,0],seed:12,bit:0,out:12},
 {n:"U",a:[2,15,11,3,14,8,6,0,15,0,0,0],seed:11,bit:0,out:11},
 {n:"R",a:[5,11,3,8,8,17,12,1,10,1,0],seed:10,bit:0,out:10},
 {n:"Q",a:[11,2,7,16,17,15,5,4,0,3],seed:9,bit:0,out:10}];
 const frames=[],records=[];
 for(const s of specs){
 const l=[0],b=Array(s.seed+1);b[s.seed]=s.bit;
 for(const v of s.a)l.push(Math.floor((v+l[l.length-1])/10));
 for(let i=s.seed-1;i>=0;i--)b[i]=Math.floor((s.a[i]+b[i+1])/10);
 const g=b[0],a=s.a,output=Array.from({length:s.out},(_,i)=>g===0?2*a[i]+l[i]+b[i+1]-10*(l[i+1]+b[i]):i===0?a[0]+1-10*l[1]:a[i]+a[i-1]+l[i]+b[i]-10*(l[i+1]+b[i-1]));
 if(output.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("frame output "+s.n);
 records.push({...s,low:l,back:b,grow:g,output});
 const z=[],add=(...xs)=>z.push(...xs);
 add("private theorem frame_"+s.n+" (v : Nat → Nat) (N : Nat)",
 "    (hv : Admissible N v) (hRoom : "+a.length+" ≤ N)",
 "    (hp : "+vec("v",a.length)+" = "+lit(a)+")",
 "    (hb : backCarry v N "+s.seed+" = "+s.bit+") :",
 "    carry v N = "+g+" ∧ "+vec("nextColumns v N",s.out)+" = "+lit(output)+" := by");
 for(let i=0;i<a.length;i++)add("  have hv"+i+" : v "+i+" = "+a[i]+" := by",
 "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp","    exact he");
 add("  have hl0 : carry v 0 = 0 := rfl");
 for(let i=0;i<a.length;i++)add("  have hl"+(i+1)+" : carry v "+(i+1)+" = "+l[i+1]+" := by",
 "    change (v "+i+" + carry v "+i+") / 10 = "+l[i+1],"    rw [hv"+i+", hl"+i+"]");
 add("  have hb"+s.seed+" : backCarry v N "+s.seed+" = "+s.bit+" := hb");
 for(let i=s.seed-1;i>=0;i--)add("  have hb"+i+" : backCarry v N "+i+" = "+b[i]+" := by",
 "    have he := back_step v N "+i+" hv (by omega)","    rw [hv"+i+", hb"+(i+1)+"] at he","    exact he");
 add("  have hg : carry v N = "+g+" := by","    simpa only [backCarry, Nat.sub_zero] using hb0");
 for(let i=0;i<s.out;i++){
 add("  have hn"+i+" : nextColumns v N "+i+" = "+output[i]+" := by");
 if(g===1&&i===0)add("    have he := next_column_overflow_outer v N (by omega) hg","    rw [hv0, hl1] at he","    omega");
 else if(g===1)add("    have he := growing_balance v N "+i+" hv (by omega) (by omega) hg",
 "    change nextColumns v N "+i+" + 10 * (carry v "+(i+1)+" + backCarry v N "+(i-1)+") =",
 "      v "+i+" + v "+(i-1)+" + carry v "+i+" + backCarry v N "+i+" at he",
 "    rw [hv"+i+", hv"+(i-1)+", hl"+(i+1)+", hb"+(i-1)+", hl"+i+", hb"+i+"] at he","    omega");
 else add("    have he := nongrowing_balance v N "+i+" hv (by omega) hg",
 "    change nextColumns v N "+i+" + 10 * (carry v "+(i+1)+" + backCarry v N "+i+") =",
 "      2 * v "+i+" + carry v "+i+" + backCarry v N "+(i+1)+" at he",
 "    rw [hv"+i+", hl"+(i+1)+", hb"+i+", hl"+i+", hb"+(i+1)+"] at he","    omega");
 }
 add("  exact ⟨hg, by rw ["+Array.from({length:s.out},(_,i)=>"hn"+i).join(", ")+"]⟩");
 frames.push(z.join("\n"));
 }
 for(let i=0;i<specs.length-1;i++)if(JSON.stringify(records[i].output)!==JSON.stringify(specs[i+1].a))throw Error("row link "+i);
 const z=[],add=(...xs)=>z.push(...xs);
 add("theorem six_back_one_a_back_one_forces_ninth_three",
 "    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L)",
 "    (hPrefix : "+vec("f",13)+" = "+lit(specs[0].a)+")",
 "    (hFBack : backCarry f L 6 = 1)",
 "    (hABack : backCarry (nextColumns f L) (L + 1) 7 = 1) :",
 "    (iterPairs f L 6).1 = L + 3 ∧",
 "    Admissible (L + 3) (iterPairs f L 6).2 ∧",
 "    "+vec("(iterPairs f L 6).2",6)+" = [11, 2, 7, 16, 17, 15] ∧",
 "    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 9 = 3 := by",
 "  let a := nextColumns f L","  let e := nextColumns a (L + 1)",
 "  let d := nextColumns e (L + 2)","  let u := nextColumns d (L + 3)",
 "  let r := nextColumns u (L + 3)","  let q := nextColumns r (L + 3)","  let s := nextColumns q (L + 3)");
 const widths=["L","L + 1","L + 2","L + 3","L + 3","L + 3","L + 3"],vars=["f","a","e","d","u","r","q"],nexts=["a","e","d","u","r","q","s"];
 const nextWidths=["L + 1","L + 2","L + 3","L + 3","L + 3","L + 3","L + 4"];
 const prefixNames=["hPrefix","hAPrefix","hEPrefix","hDPrefix","hUPrefix","hRPrefix","hQPrefix"];
 const admNames=["hf","hAdmA","hAdmE","hAdmD","hAdmU","hAdmR","hAdmQ"];
 const propagate=(v,W,start,end,prefix,adm,hStart,label)=>{
 add("  have h"+label+"Back"+start+" : backCarry "+v+" ("+W+") "+start+" = 1 := "+hStart);
 for(let i=start;i<end;i++){
 add("  have h"+label+"Nine"+i+" : "+v+" "+i+" = 9 := by",
 "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) "+prefix,"    exact he",
 "  have h"+label+"Back"+(i+1)+" : backCarry "+v+" ("+W+") "+(i+1)+" = 1 := by",
 "    have he := back_step "+v+" ("+W+") "+i+" "+adm+" (by omega)",
 "    have hb := back_bit "+v+" ("+W+") "+(i+1)+" "+adm,
 "    rw [h"+label+"Nine"+i+", h"+label+"Back"+i+"] at he","    omega");
 }};
 for(let j=0;j<specs.length;j++){
 const spec=specs[j],v=vars[j],W=widths[j],n=spec.n,next=nexts[j],NW=nextWidths[j],prefix=prefixNames[j],adm=admNames[j];
 if(j===0)propagate("f","L",6,13,"hPrefix","hf","hFBack","F");
 else if(j===1)propagate("a","L + 1",7,13,"hAPrefix","hAdmA","hABack","A");
 else{
 add("  have h"+n+"SeedValue : "+v+" "+spec.seed+" = "+spec.a[spec.seed]+" := by",
 "    have he := congrArg (fun xs : List Nat => xs["+spec.seed+"]?.getD 0) "+prefix,"    exact he",
 "  have h"+n+"Back"+spec.seed+" : backCarry "+v+" ("+W+") "+spec.seed+" = 0 :=",
 "    back_small "+v+" ("+W+") "+spec.seed+" "+adm+" (by omega) (by omega)");
 }
 const np="h"+next.toUpperCase()+"Prefix";
 add("  obtain ⟨h"+n+"Grow, "+np+"⟩ :=",
 "    frame_"+n+" "+v+" ("+W+") "+adm+" (by omega) "+prefix+" h"+n+"Back"+spec.seed,
 "  change "+vec(next,spec.out)+" = "+lit(records[j].output)+" at "+np,
 "  have hw"+n+" : nextWidth "+v+" ("+W+") = "+NW+" := by",
 "    simp only [nextWidth, h"+n+"Grow, Nat.one_ne_zero, if_true, if_false] <;> omega",
 "  have hAdm"+next.toUpperCase()+" : Admissible ("+NW+") "+next+" := by",
 "    have he := NormalizationBridge.admissible_next "+v+" ("+W+") "+adm,
 "    rw [hw"+n+"] at he","    exact he");
 }
 add("  have hSameQ : iterPairs f L 6 = (L + 3, q) := by",
 "    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]",
 "  have hSameS : iterPairs f L 7 = (L + 4, s) := by",
 "    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]",
 "  have hS9 : s 9 = 3 := by",
 "    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hSPrefix","    exact he",
 "  refine ⟨?_, ?_, ?_, ?_, ?_⟩",
 "  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ",
 "  · rw [hSameQ]","    exact hAdmQ",
 "  · rw [hSameQ]","    exact congrArg (fun xs : List Nat => xs.take 6) hQPrefix",
 "  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameS",
 "  · exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 9) hSameS).trans hS9");
 const moduleInput={schema:"p196-a-high-branch-source-input-v1",engine:input.engine,parser:input.parser,
 module:"P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture",imports:["P196.Foundations.LychrelDigitSums"],
 opens:"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",
 endpoints:[{name:"six_back_one_a_back_one_forces_ninth_three",arity:7,declaration:helpers+"\n\n"+frames.join("\n\n")+"\n\n"+z.join("\n")}],
 dependencies:[{role:"Foundation",...input.foundation},{role:"primitive helper source",...input.primitives}],
 note:"SOURCE_ONLY_UNCOMPILED. Actual reflected F carry6=1 and actual reflected A carry7=1. Every later boundary follows from a small column; no chosen tail or interior completion is assumed. SAME iterPairs6/7 yields Qprefix6 and S9=3."};
 return{...build(moduleInput),moduleInput:U.json(moduleInput),frames:U.json({schema:"p196-a-high-symbolic-frame-ledger-v1",status:"SOURCE_ONLY_UNCOMPILED",records,free_tail_bits_assumed:0,frame_F_A_seeds:"Derived from actual F6/A7 reflected carries across the known nine intervals.",later_seeds:"Derived by back_small at E12,D12,U11,R10,Q9."})};
}