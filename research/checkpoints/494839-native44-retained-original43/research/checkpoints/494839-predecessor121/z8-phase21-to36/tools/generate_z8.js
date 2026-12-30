#!/usr/bin/env node
'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
function generateZ8Finite(data) {
 const phaseRows=data.stages.map(s=>({phase:s.phase,rows:(s.phase===36?data.final_head_only:s.rows).map(q=>q.slice())}));
 const key=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n);
 const arr=q=>"["+q.join(",")+"]";
 const tree=qs=>{if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+arr(qs[m])+" "+tree(qs.slice(m+1))+")";};
 const mapping=[];
 let out="import P196.W20ScalarT240.PrefixTreeMembership\nimport P196.W20ScalarT240.HeadDomains\n\nnamespace W20ScalarT240.Terminal21EighteenTo36Trees\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
 out+="/-- Only the actual head domain and the original phase27 guard are used.\nThe phase36 tree is the saved head-only set; no terminal prefix or U label\nis imposed by this guard. -/\ndef targetGuard (s : Nat) (q : List Nat) : Bool :=\n  decide (headDigit q ∈ headDomain s) &&\n  (if s = 27 then decide (q.getD 6 0 ≠ 10) else true)\n\n";
 for(const s of phaseRows){
  const sorted=s.rows.slice().sort((a,b)=>key(a)<key(b)?-1:key(a)>key(b)?1:0);
  const indices=sorted.map(q=>s.rows.findIndex(r=>JSON.stringify(r)===JSON.stringify(q)));
  mapping.push({phase:s.phase,rows:s.rows.length,length:s.rows[0]?.length,sorted_original_indices:indices,sorted_rows:sorted});
  out+="def tree"+s.phase+" : PrefixTree :=\n  "+tree(sorted)+"\ndef at"+s.phase+" : List (List Nat) := members tree"+s.phase+"\n\n";
 }
 out+="theorem seedCover :\n    contains [9,5,13,6,8,7,9,13,12,5,18] tree21 = true := by\n  decide +kernel\n\n";
 for(let s=21;s<=35;s++)out+="theorem step"+s+" :\n    treeStepClaim "+s+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n\n";
 out+="/-- The saved final set already excludes15 without any phase36 filter. -/\ntheorem finalFifths :\n    at36.all (fun q => decide (q.getD 4 0 ∈ [0,9,13])) = true := by\n  decide +kernel\n\n";
 out+="/-- Both possible actual omitted carries give the same phase21 prefix. -/\ntheorem phase20EightRaw : ∀ c : Fin 2,\n    (partialRaw 20 [12,15,9,3,3,14,2,16,15,15,9,8] c.val).drop (advance 20) =\n      [9,5,13,6,8,7,9,13,12,5,18] := by\n  decide +kernel\n\n";
 for(const n of ["seedCover",...Array.from({length:15},(_,i)=>"step"+(21+i)),"finalFifths","phase20EightRaw"])out+="#print axioms "+n+"\n";
 out+="end W20ScalarT240.Terminal21EighteenTo36Trees\n";
 return {source:out,mapping};
}
const actualPrefix = "import P196.W20ScalarT240.Terminal21EighteenTo36Trees\nimport P196.W20ScalarT240.Terminal20TwelveWidthTwelve\nimport P196.W20ScalarT240.Terminal20LowTwelveSources\n\nnamespace W20ScalarT240.Terminal20TwelveTwelfthEightCut\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership ActualPrefixForward\nopen Terminal21EighteenTo36Trees Terminal20ThreeFiveFourteenLowCoreSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 100000\n\n/-- The same actual rows reach a saved head-only final domain.\nOnly the original phase27 inequality is imposed along this chain. -/\ntheorem caps_phase21_eighteen_phase36_fifth_profile\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)\n    (h21 : (rows.getD (b+21) []).take 11 = [9,5,13,6,8,7,9,13,12,5,18])\n    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10) :\n    (rows.getD (b+36) []).getD 4 0 ∈ [0,9,13] := by\n  let Q (s : Nat) := rows.getD (b+s) []\n  change (Q 21).take 11 = [9,5,13,6,8,7,9,13,12,5,18] at h21\n  change (Q 27).getD 6 0 ≠ 10 at h27\n  have hw10 : 10 ≤ width := Nat.le_trans (by decide : 10 ≤ 11) hw11\n  have hw9 : 9 ≤ width := Nat.le_trans (by decide : 9 ≤ 11) hw11\n  have hw8 : 8 ≤ width := Nat.le_trans (by decide : 8 ≤ 11) hw11\n  have hlen (s : Nat) (hs : s ≤ 36) : (Q s).length = width :=\n    (caps_head_data width rows hc (b+s)\n      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length\n  have crop (s k j : Nat) (hs : s ≤ 36) (hk : k ≤ width) (hj : j < k) :\n      ((Q s).take k).getD j 0 = (Q s).getD j 0 := by\n    exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj\n  have actualHead (s k : Nat) (hs : s ≤ 36) (hk0 : 0 < k) (hk : k ≤ width)\n      (ports : headDomain (b+s) = headDomain s) :\n      headDigit ((Q s).take k) ∈ headDomain s := by\n    unfold headDigit\n    rw [crop s k 0 hs hk hk0]\n    have original := caps_head_domain width rows hc (b+s)\n      (by rcases hb with rfl | rfl | rfl <;> omega)\n    change (Q s).getD 0 0 ∈ headDomain (b+s) at original\n    rw [ports] at original\n    exact original\n";
const actualSuffix = "  have final := of_decide_eq_true (List.all_eq_true.mp finalFifths _ reach36)\n  rw [crop 36 8 4 (by decide) hw8 (by decide)] at final\n  exact final\n\ntheorem caps_phase21_eighteen_phase36_fifteen_impossible\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)\n    (h21 : (rows.getD (b+21) []).take 11 = [9,5,13,6,8,7,9,13,12,5,18])\n    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)\n    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) : False := by\n  have profile := caps_phase21_eighteen_phase36_fifth_profile\n    width rows hc b hb hw11 h21 h27\n  rw [h36] at profile\n  exact (by decide : (15 : Nat) ∉ [0,9,13]) profile\n\n/-- Original LOW/N12 hypotheses exclude twelfth coefficient8.\nThe width12 consequence and V5 prefix are reused; both possible actual\nphase20 inward carries give the same forbidden phase21 prefix. -/\ntheorem caps_phase20_low_twelve_twelfth_not_eight\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)\n    (h20 : (rows.getD (b+20) []).take 4 = [12,15,9,3])\n    (hA : (rows.getD (b+20) []).getD 4 0 = 3)\n    (hB : (rows.getD (b+20) []).getD 5 0 = 5 ∨\n      (rows.getD (b+20) []).getD 5 0 = 14)\n    (hC : (rows.getD (b+20) []).getD 6 0 = 2 ∨\n      (rows.getD (b+20) []).getD 6 0 = 11)\n    (hD : (rows.getD (b+20) []).getD 7 0 = 7 ∨\n      (rows.getD (b+20) []).getD 7 0 = 16)\n    (h18 : (rows.getD (b+18) []).take 4 = [1,15,12,8])\n    (hN : (rows.getD (b+20) []).getD 8 0 = 15)\n    (h21 : (rows.getD (b+21) []).getD 8 0 = 12)\n    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)\n    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) :\n    (rows.getD (b+20) []).getD 11 0 ≠ 8 := by\n  have origin := Terminal20TwelveFiveOneForced.caps_phase20_low_twelve_five_one_forced\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36\n  have hV5 : (rows.getD (b+21) []).getD 9 0 = 5 := congrArg Prod.fst origin\n  have hw12 := Terminal20TwelveWidthTwelve.caps_phase20_low_twelve_five_width_twelve\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5\n  have back := Terminal20TwelveFiveBackward.caps_phase20_low_twelve_five_backward\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 hV5\n  intro h8\n  have hlen : (rows.getD (b+20) []).length = width :=\n    (caps_head_data width rows hc (b+20)\n      (by rcases hb with rfl | rfl | rfl <;> decide)).source_length\n  have prefix12 : (rows.getD (b+20) []).take 12 =\n      [12,15,9,3,3,14,2,16,15,15,9,8] := by\n    simpa only [back.1, h8] using\n      take_succ_getD (rows.getD (b+20) []) 11\n        (by rw [hlen]; exact Nat.lt_of_lt_of_le (by decide : 11 < 12) hw12)\n  let inward := (norm ((rows.getD (b+20) []).drop 12).reverse (scalarCarry (b+20))).2\n  have edge := caps_window_partial_edge width rows hc b hb 20 (by decide)\n    12 (by decide) hw12\n  have physical := partial_edge_forward 20 _ _ inward edge\n  let c : Fin 2 := ⟨inward, Nat.lt_succ_of_le physical.1⟩\n  have next : (rows.getD (b+21) []).take 11 =\n      [9,5,13,6,8,7,9,13,12,5,18] := by\n    have output := physical.2\n    rw [prefix12] at output\n    exact output.trans (phase20EightRaw c)\n  exact caps_phase21_eighteen_phase36_fifteen_impossible\n    width rows hc b hb hw11 next h27 h36\n\n#print axioms caps_phase21_eighteen_phase36_fifth_profile\n#print axioms caps_phase21_eighteen_phase36_fifteen_impossible\n#print axioms caps_phase20_low_twelve_twelfth_not_eight\nend W20ScalarT240.Terminal20TwelveTwelfthEightCut\n";
function generateZ8Actual(prefix,suffix) {
 let out=prefix;
 for(let t=22;t<=36;t++){
  const k=11-[24,28,32].filter(s=>s<t).length;
  out+="  have head"+t+" : headDigit ((Q "+t+").take "+k+") ∈ headDomain "+t+" :=\n    actualHead "+t+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n";
  if(t===27)out+="  have notTen27 : ((Q 27).take 10).getD 6 0 ≠ 10 := by\n    rw [crop 27 10 6 (by decide) hw10 (by decide)]\n    exact h27\n";
  out+="  have guard"+t+" : targetGuard "+t+" ((Q "+t+").take "+k+") = true := by\n    change decide (headDigit ((Q "+t+").take "+k+") ∈ headDomain "+t+") &&\n      "+(t===27?"decide (((Q 27).take 10).getD 6 0 ≠ 10)":"true")+" = true\n";
  out+=t===27?"    simpa only [Bool.and_eq_true, decide_eq_true_eq] using And.intro head27 notTen27\n":"    simpa only [Bool.and_true, decide_eq_true_eq] using head"+t+"\n";
 }
 out+="  have reach21 : (Q 21).take 11 ∈ at21 := by\n    rw [h21]\n    exact contains_mem _ _ seedCover\n";
 for(let s=21;s<=35;s++){
  const k=11-[24,28,32].filter(t=>t<s).length,kn=k-(s%4===0?1:0);
  out+="  have reach"+(s+1)+" : (Q "+(s+1)+").take "+kn+" ∈ at"+(s+1)+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+s+" (by decide)\n      "+k+" (by decide) hw"+k+" at"+s+" tree"+(s+1)+" (targetGuard "+(s+1)+")\n      reach"+s+" guard"+(s+1)+" step"+s+"\n";
 } return out+suffix;
}

const inputFile = process.argv[2];
const outputRoot = process.argv[3];
if (!inputFile || !outputRoot) throw new Error('Usage: node generate_z8.js Z8_TRANSITIONS.json output-root');
const raw = fs.readFileSync(inputFile);
const expected = {"git_blob":"af6c51d5d9a94dbb876f041125193192e4a7c636","bytes":314555,"sha256":"6481bd5f66df7b6123fb04fc694079dd174859e8ef81267ec8b5a94bc7413da9"};
const actual = {git_blob: crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+raw.length+'\0'),raw])).digest('hex'),bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex')};
if (Object.keys(expected).some(k=>actual[k]!==expected[k])) throw new Error('Saved input identity mismatch');
const data = JSON.parse(raw.toString('utf8'));
const finite = generateZ8Finite(data);
const actualSource = generateZ8Actual(actualPrefix,actualSuffix);
const root = path.join(outputRoot,'P196','W20ScalarT240');
fs.mkdirSync(root,{recursive:true});
fs.writeFileSync(path.join(root,'Terminal21EighteenTo36Trees.lean'),finite.source,{flag:'wx'});
fs.writeFileSync(path.join(root,'Terminal20TwelveTwelfthEightCut.lean'),actualSource,{flag:'wx'});
fs.writeFileSync(path.join(outputRoot,'PHASE_LITERAL_MAPPING.json'),JSON.stringify(finite.mapping,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({status:'SOURCE_GENERATED_NOT_COMPILED',modules:2,new_census:false,lean_invocations:0}));
