function assembleFiveNine(input){
  function result(raw){const i=raw.indexOf(" :\n");if(i<0)throw Error("Missing result separator");return raw.slice(i+3).trimEnd();}
  function names(text,map){return text.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);}
  function replaceOne(text,before,after){if(text.split(before).length!==2)throw Error("Nonunique frame");return text.replace(before,after);}
  const nine=input.nine;
  let selected=result(nine[1].raw).replace(/\(k-(1|2)\)/g,(_,n)=>"(k-"+(Number(n)+1)+")");
  selected=names(selected,{W:"L",d:"r",r:"p",s:"q",h:"j"});
  const first=result(nine[0].raw);
  const helperResult=replaceOne(first,"[1,a,b,h]))","[1,a,b,h] ∧\n          9 ≤ B ∧\n"+selected+"))");
  const helperRaw=`
    (k W B : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hB : W+2 = B)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 9) :
${helperResult} `;
  const helperProof=`  obtain ⟨r,L,hcanR,hadmR,hL4,hnextR,hjoinR,hmode⟩ :=
    FiveNineNineIncomingProfile.actual196_five_nine_nine_incoming_profile
      k W d (by omega) hcanon hW h0 h1 h2
  refine ⟨r,L,hcanR,hadmR,hL4,hnextR,hjoinR,?_⟩
  rcases hmode with hng | ⟨hg,hLW,hL5,a,b,h,ha,hb,hh,hprefix,hlow,hhigh⟩
  · exact Or.inl hng
  · have hvalues := hprefix
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hr0,hr1,hr2⟩
    have hselected :=
      FiveNineNineIncomingProfile.actual196_fourteen_four_five_selected_growth
        (k-1) L a b r (by omega) hcanR hL5 ha hb hr0 hr1 hr2
    simp only [Nat.sub_sub, Nat.reduceAdd] at hselected
    have hL6 : 6 ≤ L := hselected.2.1
    exact Or.inr ⟨hg,hLW,hL5,a,b,h,ha,hb,hh,hprefix,hlow,hhigh,by omega,hselected⟩
`;
  const all=input.small.concat(input.upper);
  const tails={};
  for(const a of all){
    const tail=a.name.includes("_two_")?2:a.name.includes("_three_")?3:a.name.includes("_seven_")?7:8;
    let r=result(a.raw).replace(/\(k-1\)/g,"(k-7)");
    r=names(r,{W:"N9",d:"s9",r:"r7",L:"N7",a:"a7",b:"b7",h:"h7"});
    tails[tail]=r;
  }
  const add9=` ∧
      (b9 = 0 → c9 = 0 →
${tails[2]}) ∧
      (b9 = 1 → c9 = 0 →
${tails[3]}) ∧
      (b9 = 0 → c9 = 1 →
        8 ≤ W ∧
${tails[7]}) ∧
      (b9 = 1 → c9 = 1 →
${tails[8]})`;
  let ret9=helperResult.replace(/\(k-(1|2|3)\)/g,(_,n)=>"(k-"+(Number(n)+6)+")");
  ret9=names(ret9,{W:"(M-1)",B:"W",d:"s14",r:"r7",L:"N7",a:"a7",b:"b7",h:"h7",p:"p7",q:"q7",j:"j7"});
  const add14=" ∧\n"+ret9;
  const anchor9="[0,0,0,1-c9]) ∧\n          (u = 0 → e = 1 →";
  const replacement9="[0,0,0,1-c9]"+add9+") ∧\n          (u = 0 → e = 1 →";
  const anchor14="[0,0,0,0]) ∧\n          (u = 1 →";
  const replacement14="[0,0,0,0]"+add14+") ∧\n          (u = 1 →";
  let raw=replaceOne(input.oldRaw,anchor9,replacement9);
  raw=replaceOne(raw,anchor14,replacement14);
  const fields9=["hM6","p9","q9","r9","s9","N9","b9","c9","h9","hN5","hNM","hb9","hc9","hh9"];
  for(const row of ["P9","Q9","R9","S9"])fields9.push("hcan"+row,"hadm"+row,"hnext"+row,"hjoin"+row,(row==="R9"?"hg":"hng")+row,"hpre"+row,"hlow"+row,"hhigh"+row);
  const fields14=["hW8","hM7","p14","q14","r14","s14","h14","hh14"];
  for(const row of ["P14","Q14","R14","S14"])fields14.push("hcan"+row,"hadm"+row,(row==="R14"?"hg":"hng")+row,"hnext"+row,"hjoin"+row,"hpre"+row,"hlow"+row,"hhigh"+row);
  function tuple(xs,indent){const lines=[];for(let i=0;i<xs.length;i+=8)lines.push(xs.slice(i,i+8).join(","));return lines.join(",\n"+indent);}
  let proof=`  obtain ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,hselected⟩ :=
    ThreeTenFourteenClockCompleteContinuations.actual196_three_ten_fourteen_clock_complete_continuations
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,hbranch14,hbranch8⟩ :=
    hselected ha1
  refine ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,?_,?_,hbranch8⟩
  · intro hu0 he0
    obtain ⟨${tuple(fields9,"      ")}⟩ := hbranch9 hu0 he0
    have hvalues := hpreS9
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hs0,hs1,hs2⟩
    refine ⟨${tuple(fields9.concat(["?_","?_","?_","?_"]),"      ")}⟩
`;
  for(const [tail,b,c,mod,name]of[
    [2,0,0,"FiveNineSmallIncomingProfile","actual196_five_nine_two_incoming_profile"],
    [3,1,0,"FiveNineSmallIncomingProfile","actual196_five_nine_three_incoming_profile"],
    [7,0,1,"FiveNineUpperSmallIncomingProfile","actual196_five_nine_seven_incoming_profile"],
    [8,1,1,"FiveNineUpperSmallIncomingProfile","actual196_five_nine_eight_incoming_profile"]]){
    proof+=`    · intro hb hc
      have htail : columnSum s9 N9 2 = ${tail} := by omega
      have hchain :=
        ${mod}.${name}
          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail
`;
    if(tail===7)proof+=`      have hN6 : 6 ≤ N9 := hchain.1
      refine ⟨by omega, ?_⟩
`;
    proof+=`      simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
`;
  }
  proof+=`  · intro hu0 he1
    obtain ⟨${tuple(fields14,"      ")}⟩ := hbranch14 hu0 he1
    have hvalues := hpreS14
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hs0,hs1,hs2⟩
    refine ⟨${tuple(fields14.concat(["?_"]),"      ")}⟩
    have hchain := five_nine_nine_history
      (k-6) (M-1) W s14 (by omega) hcanS14 (by omega) (by omega) hs0 hs1 hs2
    simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
`;
  const namespace="P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations";
  const name="actual196_three_ten_fourteen_five_nine_continuations";
  const source=`import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations
import P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile
import P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
import P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile

/-!
SAME-history composition of accepted FiveNine public interfaces.

All original selected310 and finite-clock witness fields remain present.
Only the two existing clock-(k-6) FiveNine rows gain incoming conclusions.
The 2/3/7/8 cases call their accepted public suppliers without reproducing
any scalar classification. The 9 case retains both modes and composes the
accepted growing-arm selection on its SAME returned canonical predecessor.
Its original ambient width is at least 9; the tail-7 arm has width at least 8.

Root95 assigned the continuation. R126 recovered the exact accepted APIs
and authored this composition. All new source remains uncompiled.
-/

namespace ${namespace}

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem five_nine_nine_history${helperRaw}:= by
${helperProof}
theorem ${name}${raw}:= by
${proof}
#print axioms ${name}

end ${namespace}
`;
  const audit=`import ${namespace}

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

#print axioms ${namespace}.${name}

example${raw}:= by
  exact ${namespace}.${name}
    k W a d ha hcanon h0 h1 h2
`;
  return {module:namespace,endpoint:namespace+"."+name,name,raw_type:raw,helper_raw_type:helperRaw,helper_proof:helperProof,proof,source,audit,type_frames:[{before:anchor9,after:replacement9},{before:anchor14,after:replacement14}],results:{tails,helperResult,ret9},fields9,fields14};
}
