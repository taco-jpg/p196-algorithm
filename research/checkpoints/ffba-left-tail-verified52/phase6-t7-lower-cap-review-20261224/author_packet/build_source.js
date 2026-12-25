const fs=require('fs'),path=require('path'),crypto=require('crypto');
const root='/workspace/scratch/ffba608bf883',out=__dirname;
const read=p=>fs.readFileSync(path.join(root,p),'utf8'),H=s=>crypto.createHash('sha256').update(s).digest('hex'),J=x=>JSON.stringify(x,null,2)+'\n';
const parentPath='provenance/phase6_sixteen_two_sources_candidate/RootEightPhaseSixThirteenTwelveSixteenPeel.lean';
const parent=read(parentPath);
if(H(parent)!=='4f1f950b8b8ca9794d92ea7493bb478786834a5a9653d510fdf19123df363ddf')throw Error('Parent source pin');
const oldName='returning_phase0_seven_thirteen_twelve_sixteen_two_sources',newName='returning_phase0_seven_thirteen_twelve_seven_lower';
const start=parent.indexOf('theorem '+oldName),end=parent.indexOf(' := by',start),oldHeader=parent.slice(start,end);
const header=oldHeader.replace(oldName,newName)+' ∧\n          (t=7 → 12≤F7.headD 0) ∧\n          (F7.headD 0=11 → m=6 ∧ (t=3 ∨ t=13))';
const rs=parent.lastIndexOf('  exact ⟨U,'),re=parent.indexOf('⟩',rs),fields=parent.slice(rs+'  exact ⟨'.length,re);
if(fields.replace(/\s/g,'').split(',').length!==156)throw Error('Parent156 fields');
const raw=`import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSixteenPeel

/-! An actual aligned source with zero reverse outlet cannot produce
phase6 residual head11 once its earlier source head is at least7.
The neutral9 source remains explicit. All physical words are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixThirteenTwelveSevenLower
open PhaseSixSevenComplete

/-- Every carry is obtained from the displayed words J and K. -/
theorem aligned_one_zero_reverse_phase6_head_lower
    (J K : List Nat) (hJ : bounded J) (hK : bounded K)
    (himage : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1)
    (hJr : exitCarry J.reverse 1=0) (hJhead : 7≤J.headD 0) :
    12≤(phase6Residual K 6).headD 0 := by
  cases J with
  | nil =>
    simp only [List.reverse_nil,exitCarry] at hJr
  | cons j N =>
    have hj : j≤18 := hJ j List.mem_cons_self
    have hjlo : 7≤j := by simpa only [List.headD_cons] using hJhead
    have hN : bounded N := by
      intro x hx
      exact hJ x (List.mem_cons_of_mem j hx)
    let c := exitCarry N.reverse 1
    have hc : c≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hout : (j+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hJr
    have hjc : j+c<10 := by omega
    let k := (j+1)%10+(j+c)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned N ((j+1)/10) 1
    have hKword : K=k::L := by
      simpa only [aligned_cons,k,L,c] using himage
    have hk : k≤18 := by
      apply hK k
      rw [hKword]
      exact List.mem_cons_self
    have hL : bounded L := by
      intro x hx
      apply hK x
      rw [hKword]
      exact List.mem_cons_of_mem k hx
    have hsource : k=9 ∨ 15≤k := by
      by_cases hj9 : j=9
      · have hc0 : c=0 := by omega
        left
        simp only [k,hj9,hc0,Nat.reduceAdd,Nat.reduceMod]
      · have hj1 : j+1<10 := by omega
        have hkform : k=2*j+1+c := by
          dsimp only [k]
          rw [Nat.mod_eq_of_lt hj1,Nat.mod_eq_of_lt hjc]
          omega
        exact Or.inr (by omega)
    let d := exitCarry L.reverse 0
    have hd : d≤1 := exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hrev : exitCarry (k::L).reverse 0=(k+d)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,d]
    have hcell : (phase6Residual K 6).headD 0=
        k%10+(6+(k+d)/10)%10 := by
      rw [hKword]
      simp only [phase6Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,hrev,Nat.reduceDiv,Nat.add_zero]
    have hq : (k+d)/10≤1 := by omega
    have hpad : (6+(k+d)/10)%10=6+(k+d)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hcell,hpad]
    rcases hsource with hk9|hklo
    · rw [hk9]
      simp only [Nat.reduceMod]
      have hnonneg : 0≤(9+d)/10 := Nat.zero_le _
      omega
    · have hq1 : (k+d)/10=1 := by omega
      have hm : k%10=k-10 := by omega
      rw [hq1,hm]
      omega

end PhaseSixThirteenTwelveSevenLower

/-- Preserve the identical complete opening and previous sixteen-source
result. The t7 branch has actual phase7 fourth cell at least12. -/
`;
const proof=` := by
  obtain ⟨${fields}⟩ :=
    returning_phase0_seven_thirteen_twelve_sixteen_two_sources Q h F7 hrow7
  have hlower : t=7 → 12≤F7.headD 0 := by
    intro ht
    have hports : m=15 ∧ n=6 ∧ p=13 ∧ exitCarry J.reverse 1=0 := by
      rcases hfourOpen with h0|h1|h2|h3
      · omega
      · omega
      · obtain ⟨ha,hb,hm,hn,ht7,hp,hc⟩ := h2
        exact ⟨hm,hn,hp,hc⟩
      · omega
    obtain ⟨hw5,hs,C2,D2,k2,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
      hC1word,hD1word,hE1word,hk2,h4tail,hC2image,h2tail,hD2r,hD2f,
      hJlower,hJupper⟩ := hseven ht
    have hKfixed : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1 := by
      simpa only [ht,hports.2.2.1,Nat.reduceDiv,Nat.reduceAdd] using hKimage
    have hb := PhaseSixThirteenTwelveSevenLower.aligned_one_zero_reverse_phase6_head_lower
      J K hJ hK hKfixed hports.2.2.2 hJlower
    have hmap : PhaseSixSevenComplete.phase6Residual K 6=F7++[4] := by
      simpa only [hports.2.1] using hnext
    have hhead : (F7++[4]).headD 0=F7.headD 0 := by
      cases F7 with
      | nil => exact False.elim (hF7ne rfl)
      | cons f F0 => rfl
    simpa only [hmap,hhead] using hb
  have heleven : F7.headD 0=11 → m=6 ∧ (t=3 ∨ t=13) := by
    intro h11
    have htne : t≠7 := by
      intro ht
      have hb := hlower ht
      omega
    rcases hfourOpen with h0|h1|h2|h3
    · obtain ⟨ha,hb,hm,hn,ht,hp,hc⟩ := h0
      exact ⟨hm,Or.inl ht⟩
    · obtain ⟨ha,hb,hm,hn,ht,hp,hc⟩ := h1
      exact ⟨hm,Or.inl ht⟩
    · obtain ⟨ha,hb,hm,hn,ht,hp,hc⟩ := h2
      exact False.elim (htne ht)
    · obtain ⟨ha,hb,hm,hn,ht,hp,hc⟩ := h3
      exact ⟨hm,Or.inr ht⟩
  exact ⟨${fields},hlower,heleven⟩

#print axioms PhaseSixThirteenTwelveSevenLower.aligned_one_zero_reverse_phase6_head_lower
#print axioms ${newName}
end UniformCapLeftTailDynamics
`;
const source=raw+header+proof,name='RootEightPhaseSixThirteenTwelveSevenLower.lean';
fs.writeFileSync(path.join(out,name),source);fs.mkdirSync(path.join(out,'support'),{recursive:true});
fs.writeFileSync(path.join(out,'support/RootEightPhaseSixThirteenTwelveSixteenPeel.lean'),parent);
const support=[['RootEightPhaseSixSevenComplete.lean.txt','p196-runtime/root35/eleven_next_lower_candidate/dependencies/RootEightPhaseSixSevenComplete.lean.txt'],['NeutralRunInverse.lean','provenance/b12_late_head_correlations_cc9_tail_review/accepted_support/NeutralRunInverse.lean']];
for(const [n,p]of support)fs.writeFileSync(path.join(out,'support',n),read(p));
const scan=eval('('+read('provenance/completion35_assembly/scan_complete_headers.js')+')'),parsed=scan(source),checks=[];
function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
check('Two public endpoints and exact audits',parsed.headers.length===2&&parsed.audits.length===2);
check('Entire prior physical header remains literal prefix',parsed.headers.find(x=>x.name===newName).statement.startsWith(oldHeader.replace(oldName,newName)));
check('All156 old constructor fields retained',source.includes('  exact ⟨'+fields+',hlower,heleven⟩'));
check('Real aligned source and reverse quotient retained',source.includes('himage : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1')&&source.includes('hJr : exitCarry J.reverse 1=0')&&source.includes('let d := exitCarry L.reverse 0'));
check('Neutral9 branch explicitly kept',source.includes('have hsource : k=9 ∨ 15≤k')&&source.includes('by_cases hj9 : j=9'));
check('Complete terminal4 map retained',source.includes('phase6Residual K 6=F7++[4]'));
check('No known diagnosed tactic or proof holes',!/(\bsorry\b|\badmit\b|\bby_contra\b|\brw\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add))/m.test(source));
for(const h of parsed.headers)check('Matching endpoint audit '+h.endpoint,parsed.audits.includes(h.endpoint));
const report={schema:'p196-phase6-t7-lower-source-author/v1',status:'SOURCE_COMPLETE_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',module:'P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSevenLower',source_sha256:H(source),source_utf8_bytes:Buffer.byteLength(source),public_endpoints:2,source_parent_sha256:H(parent),selected_in_completion36:false,prior_result_fields:156,result_fields:158,result:'Actual t7 implies F7.head>=12. Therefore F7.head11 forces m6 and t3 or13. All prior words and same-word peel remain.',compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,remote_calls:0};
fs.writeFileSync(path.join(out,'endpoint_statements.json'),J(parsed));fs.writeFileSync(path.join(out,'author_report.json'),J(report));fs.writeFileSync(path.join(out,'author_validation.json'),J({execution_context:'LOCAL_NODE_SOURCE_GENERATION_AND_METADATA_ONLY',checks,passed:checks.length}));
console.log(J({source_sha256:H(source),source_utf8_bytes:Buffer.byteLength(source),endpoints:2,checks:checks.length,selected_in_completion36:false}));
