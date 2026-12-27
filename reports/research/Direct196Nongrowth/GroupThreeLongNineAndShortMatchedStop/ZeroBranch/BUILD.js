"use strict";
function build(I){
 const H=new Function(I.hash_helper.raw+";return {utf8,sha256,gitBlob};")();
 const P=new Function(I.parser.raw+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const list=a=>"["+a.join(", ")+"]";
 const cols=(q,n)=>list(Array.from({length:n},(_,i)=>q+" "+i));
 function helper(name){
  const src=I.dependencies.PrimitiveDonor.raw,start=src.indexOf("private theorem "+name);
  if(start<0)throw Error("missing helper "+name);
  const rest=src.slice(start+1),end=rest.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);
  return (end<0?src.slice(start):src.slice(start,start+1+end)).trim()+"\n";
 }
 function frame(R){
  const width=R.clock?"L + 1":"L";
  const input=cols("q",R.input.length)+" = "+list(R.input);
  const next=cols("nextColumns q L",R.out.length)+" = "+list(R.out);
  let s="private theorem frame_"+R.id+"\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : "+R.minWidth+" ≤ L)\n    (hp : "+input+")";
  if(R.backZeroSix)s+="\n    (hBack6 : backCarry q L 6 = 0)";
  s+=" :\n    carry q L = "+R.clock+" ∧ nextWidth q L = "+width;
  if(R.out.length)s+=" ∧\n    Admissible ("+width+") (nextColumns q L) ∧\n    "+next;
  if(R.edge)s+=" ∧\n    nextColumns q L "+R.edge.index+" = "+R.edge.offset+" + backCarry q L "+(R.edge.index+1)+" ∧\n    nextColumns q L "+R.edge.index+" ≤ "+R.edge.bound;
  s+=" := by\n";
  for(let i=0;i<R.used;i++)s+="  have hp"+i+" : q "+i+" = "+R.input[i]+" := by\n    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp\n    exact he\n";
  const lowMax=Math.max(R.out.length,R.edge?R.edge.index+1:0);
  if(lowMax){
   s+="  have hl0 : carry q 0 = 0 := rfl\n";
   for(let i=1;i<=lowMax;i++)s+="  have hl"+i+" : carry q "+i+" = "+R.low[i]+" := by\n    change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = "+R.low[i]+"\n    rw [hp"+(i-1)+", hl"+(i-1)+"]\n";
  }
  if(R.backZeroSix){
   s+="  have hb6 : backCarry q L 6 = 0 := hBack6\n";
   for(let i=6;i<R.used-1;i++)s+="  have hb"+(i+1)+" : backCarry q L "+(i+1)+" = 0 :=\n    (back_nine_step q L "+i+" hq (by omega) hp"+i+").symm.trans hb"+i+"\n";
  }
  for(let i=R.used-1;i>=0;i--){
   if(R.backZeroSix&&i>=6)continue;
   const v=R.input[i],b=R.back[i];
   s+="  have hb"+i+" : backCarry q L "+i+" = "+b+" := ";
   if(v>=10)s+="\n    back_high q L "+i+" hq (by omega) (by omega)\n";
   else if(v<=8)s+="\n    back_small q L "+i+" hq (by omega) (by omega)\n";
   else s+="by\n    have he := back_step q L "+i+" hq (by omega)\n    rw [hp"+i+", hb"+(i+1)+"] at he\n    exact he\n";
  }
  s+="  have hClock : carry q L = "+R.clock+" := by\n    simpa only [backCarry, Nat.sub_zero] using hb0\n";
  s+="  have hWidth : nextWidth q L = "+width+" := by\n    unfold nextWidth\n    exact "+(R.clock?"if_neg (by omega)":"if_pos hClock")+"\n";
  if(R.out.length)s+="  have hNext : Admissible ("+width+") (nextColumns q L) := by\n    have he := NormalizationBridge.admissible_next q L hq\n    rw [hWidth] at he\n    exact he\n";
  for(let i=0;i<R.out.length;i++){
   s+="  have hy"+i+" : nextColumns q L "+i+" = "+R.out[i]+" := by\n";
   if(R.clock&&i===0){
    s+="    have he := next_column_overflow_outer q L hq.1 hClock\n    rw [hl1, hp0] at he\n    omega\n";
   }else if(R.clock){
    s+="    have he := growing_balance q L "+i+" hq (by omega) (by omega) hClock\n";
    s+="    change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") =\n      q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i+" at he\n";
    s+="    rw [hp"+i+", hp"+(i-1)+", hl"+(i+1)+", hb"+(i-1)+", hl"+i+", hb"+i+"] at he\n    omega\n";
   }else{
    s+="    have he := nongrowing_balance q L "+i+" hq (by omega) hClock\n";
    s+="    change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") =\n      2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he\n";
    s+="    rw [hp"+i+", hl"+(i+1)+", hb"+i+", hl"+i+", hb"+(i+1)+"] at he\n    omega\n";
   }
  }
  if(R.edge){
   const i=R.edge.index;
   s+="  have hEdge : nextColumns q L "+i+" = "+R.edge.offset+" + backCarry q L "+(i+1)+" := by\n";
   s+="    have he := nongrowing_balance q L "+i+" hq (by omega) hClock\n";
   s+="    change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") =\n      2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1)+" at he\n";
   s+="    rw [hp"+i+", hl"+(i+1)+", hb"+i+", hl"+i+"] at he\n    omega\n";
   s+="  have hBound : nextColumns q L "+i+" ≤ "+R.edge.bound+" := by\n    have he := back_bit q L "+(i+1)+" hq\n    omega\n";
  }
  if(!R.out.length)s+="  exact ⟨hClock, hWidth⟩\n";
  else s+="  exact ⟨hClock, hWidth, hNext, by rw ["+R.out.map((_,i)=>"hy"+i).join(", ")+"]"+(R.edge?", hEdge, hBound":"")+"⟩\n";
  return s;
 }

 const qHeader="theorem q_fourteen_prefix_forces_fifth_thirteen\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)\n    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16]) :\n    let N := L + 1\n    let s := nextColumns q L\n    let t := nextColumns s N\n    let w := nextColumns t N\n    carry q L = 1 ∧ nextWidth q L = N ∧ Admissible N s ∧\n    carry s N = 0 ∧ nextWidth s N = N ∧ Admissible N t ∧\n    carry t N = 0 ∧ nextWidth t N = N ∧ Admissible N w ∧\n    carry w N = 0 ∧ nextWidth w N = N ∧\n    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧\n    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧\n    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧\n    s 5 = 13 ∧ s 6 = 12";
 const qProof=" := by\n  let s := nextColumns q L\n  let t := nextColumns s (L + 1)\n  let w := nextColumns t (L + 1)\n  obtain ⟨hqg, hwq, hs, hSPrefix⟩ := frame_Q q L hq hL hp\n  obtain ⟨hsng, hws, ht, hTPrefix⟩ :=\n    frame_S s (L + 1) hs (by omega) hSPrefix\n  obtain ⟨htng, hwt, hw, hWPrefix⟩ :=\n    frame_T t (L + 1) ht (by omega) hTPrefix\n  obtain ⟨hwng, hww⟩ := frame_W w (L + 1) hw (by omega) hWPrefix\n  have hs5 : s 5 = 13 := by\n    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hSPrefix\n    exact he\n  have hs6 : s 6 = 12 := by\n    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hSPrefix\n    exact he\n  exact ⟨hqg, hwq, hs, hsng, hws, ht, htng, hwt, hw, hwng, hww,\n    hSPrefix, hTPrefix, hWPrefix, hs5, hs6⟩\n";
 const fHeader="theorem six_back_zero_forces_fifth_thirteen\n    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 13 ≤ L)\n    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] =\n      [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])\n    (hBack6 : backCarry f L 6 = 0) :\n    let a := nextColumns f L\n    let e := nextColumns a (L + 1)\n    let d := nextColumns e (L + 2)\n    let u := nextColumns d (L + 3)\n    let r := nextColumns u (L + 3)\n    let q := nextColumns r (L + 3)\n    let s := nextColumns q (L + 3)\n    let t := nextColumns s (L + 4)\n    let w := nextColumns t (L + 4)\n    carry f L = 1 ∧ carry a (L + 1) = 1 ∧ carry e (L + 2) = 1 ∧\n    carry d (L + 3) = 0 ∧ carry u (L + 3) = 0 ∧ carry r (L + 3) = 0 ∧\n    carry q (L + 3) = 1 ∧ iterPairs f L 7 = (L + 4, s) ∧\n    Admissible (L + 4) s ∧ carry s (L + 4) = 0 ∧\n    carry t (L + 4) = 0 ∧ carry w (L + 4) = 0 ∧ s 5 = 13 ∧ s 6 = 12 ∧\n    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16] ∧\n    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧\n    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧\n    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧\n    r 8 = 3 + backCarry u (L + 3) 9 ∧ r 8 ≤ 4";
 const fProof=" := by\n  let a := nextColumns f L\n  let e := nextColumns a (L + 1)\n  let d := nextColumns e (L + 2)\n  let u := nextColumns d (L + 3)\n  let r := nextColumns u (L + 3)\n  let q := nextColumns r (L + 3)\n  let s := nextColumns q (L + 3)\n  let t := nextColumns s (L + 4)\n  let w := nextColumns t (L + 4)\n  obtain ⟨hFGrow, hwF, hA, hAPrefix⟩ := frame_F f L hf hL hp hBack6\n  obtain ⟨hAGrow, hwA0, hE, hEPrefix⟩ :=\n    frame_A a (L + 1) hA (by omega) hAPrefix\n  have hwA : nextWidth a (L + 1) = L + 2 := hwA0\n  obtain ⟨hEGrow, hwE0, hD, hDPrefix⟩ :=\n    frame_E e (L + 2) hE (by omega) hEPrefix\n  have hwE : nextWidth e (L + 2) = L + 3 := hwE0\n  obtain ⟨hDNg, hwD, hU, hUPrefix⟩ :=\n    frame_D d (L + 3) hD (by omega) hDPrefix\n  obtain ⟨hUNg, hwU, hR, hRPrefix, hR8, hR8Bound⟩ :=\n    frame_U u (L + 3) hU (by omega) hUPrefix\n  obtain ⟨hRNg, hwR, hQ, hQPrefix⟩ :=\n    frame_R r (L + 3) hR (by omega) hRPrefix\n  obtain ⟨hQGrow, hwQ0, hS, hSNg, _hwS, _hT, hTNg, _hwT, _hW, hWNg, _hwW,\n      hSPrefix, hTPrefix, hWPrefix, hS5, hS6⟩ :=\n    q_fourteen_prefix_forces_fifth_thirteen q (L + 3) hQ (by omega) hQPrefix\n  have hwQ : nextWidth q (L + 3) = L + 4 := hwQ0\n  have hSame : iterPairs f L 7 = (L + 4, s) := by\n    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]\n  exact ⟨hFGrow, hAGrow, hEGrow, hDNg, hUNg, hRNg, hQGrow, hSame,\n    hS, hSNg, hTNg, hWNg, hS5, hS6, hQPrefix, hSPrefix, hTPrefix, hWPrefix,\n    hR8, hR8Bound⟩\n";

 let source="import P196.Foundations.LychrelDigitSums\n\n/-! Arbitrary-width back-six-zero branch of the retained F prefix. Exact low and\nreflected carries produce the Q14 prefix, a forbidden S coefficient13, and\nthree later nongrowth clocks. Source only; no occurrence or native claim. -/\n";
 source+="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"\n\n";
 source+=I.helperNames.map(helper).join("\n")+"\n";
 source+=I.rows.map(frame).join("\n")+"\n"+qHeader+qProof+"\n"+fHeader+fProof;
 source+="\n#print axioms q_fourteen_prefix_forces_fifth_thirteen\n#print axioms six_back_zero_forces_fifth_thirteen\nend "+I.module+"\n";
 const names=["q_fourteen_prefix_forces_fifth_thirteen","six_back_zero_forces_fifth_thirteen"];
 let audit="import "+I.module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const endpoints=names.map(name=>{const d=P.decl(source,"theorem "+name);audit+="example\n    "+d.domain+" :\n    "+d.result+" := by\n  exact "+I.module+"."+name+" "+d.names.join(" ")+"\n\n";return{name,arity:d.names.length,arguments:d.names,header:d.header,return_type:d.result,binder_groups:d.groups};});
 audit+=names.map(name=>"#print axioms "+I.module+"."+name).join("\n")+"\n";
 const metadata={schema:"p196-back-zero-future-endpoints-v1",status:I.status,module:I.module,imports:["P196.Foundations.LychrelDigitSums"],source:pin(source),audit:pin(audit),endpoints,dependencies:Object.entries(I.dependencies).map(([role,x])=>({role,...x.pin})),scope:I.qualifications};
 const note={schema:"p196-back-zero-future-construction-note-v1",claim:"General admissible F with the exact13-prefix and actual backCarry F L6=0 forces seventh row S5=13 and three later nongrowth clocks.",source:pin(source),audit:pin(audit),widths:"L,L+1,L+2,L+3,L+3,L+3,L+3,L+4,L+4,L+4",clocks:[1,1,1,0,0,0,1,0,0,0],materialIntermediate:"Q6=16 implies S6=12, whose reflected carry fixes T5=8.",primitiveHelpers:I.helperNames.map(name=>({name,donor:I.dependencies.PrimitiveDonor.pin,copy:pin(helper(name))})),rowSpecifications:I.rows,lookup:I.lookup,qualifications:I.qualifications};
 const out={source,audit,endpoints:JSON.stringify(metadata,null,2)+"\n",note:JSON.stringify(note,null,2)+"\n"};
 return Object.fromEntries(Object.entries(out).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
