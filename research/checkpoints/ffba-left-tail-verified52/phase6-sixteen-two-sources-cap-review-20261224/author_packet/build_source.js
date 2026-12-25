const fs=require('fs'),path=require('path'),crypto=require('crypto');
const root='/workspace/scratch/ffba608bf883',out=__dirname;
const read=p=>fs.readFileSync(path.join(root,p),'utf8'),H=s=>crypto.createHash('sha256').update(s).digest('hex'),J=x=>JSON.stringify(x,null,2)+'\n';
const parent=read('provenance/phase6_sixteen_sources_candidate/RootEightPhaseSixThirteenTwelveSixteenSources.lean');
const peel=read('p196-runtime/cap35/opening_phase4_peel_candidate/packet/RootEightOpeningThirteenTwelvePhaseFourPeel.lean');
if(H(parent)!=='a2f4adb5480ea4eafeead73ecf3b792b8b8cef4d6499e25a73a588246c7571ca'||H(peel)!=='3f46008206ed2c1bfe894805fe532ff79f69ffc763f829c57ef58c0ac0b62684')throw Error('Dependency source pin');
const oldName='returning_phase0_seven_thirteen_twelve_sixteen_sources',newName='returning_phase0_seven_thirteen_twelve_sixteen_two_sources';
const at=parent.indexOf('theorem '+oldName),end=parent.indexOf(' := by',at),oldHeader=parent.slice(at,end);
const last=oldHeader.lastIndexOf('          (F7.headD 0=16 →');if(last<0)throw Error('Missing original complete conditional');
const twoConditional=oldHeader.slice(last).replace('ThreeOpeningSources','PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources');
const header=oldHeader.replace(oldName,newName)+' ∧\n          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel C1 D1 E1 J w s) ∧\n'+twoConditional;
const retStart=parent.lastIndexOf('  exact ⟨U,'),retEnd=parent.indexOf('⟩',retStart),fieldsText=parent.slice(retStart+'  exact ⟨'.length,retEnd);
const fields=fieldsText.replace(/\s/g,'').split(',');if(fields.length!==154||fields.at(-1)!=='hsixteen')throw Error('Original154 fields');
const hseven=peel.slice(peel.indexOf('  have hseven :'),peel.indexOf('  have hthirteen :'));
if(!hseven.includes('seven_thirteen_complete_peel'))throw Error('Missing reviewed peel call');
const strongStart=parent.indexOf('  have hsixteen :'),strongEnd=parent.indexOf(' := by',strongStart);
const strongHeader=parent.slice(strongStart,strongEnd).replace('hsixteen :','hsixteen_two :').replace('ThreeOpeningSources','PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources');
const raw=`import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSixteenSources
import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel

/-! Join the same phase6 sixteen-source state to the complete reviewed
phase4/3/2 peel. Two actual earlier suffix states remain; the inlet1
neutral9 state, all original words and the terminal4 are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSixThirteenTwelveSixteenPeel

abbrev TwoOpeningSources (a b m t p j c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ m=6 ∧ t=3 ∧ p=3 ∧ j=4 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ j=9 ∧ c=0)

/-- The actual bound on the identical J removes only the middle earlier state. -/
theorem retain_two_opening_sources
    (J N : List Nat) (a b m t p j : Nat)
    (hword : J=j::N)
    (hrows : ThreeOpeningSources a b m t p j (exitCarry N.reverse 1))
    (hseven : t=7 → 7≤J.headD 0) :
    TwoOpeningSources a b m t p j (exitCarry N.reverse 1) := by
  rcases hrows with h0|h1|h2
  · exact Or.inl h0
  · obtain ⟨ha,hb,hm,ht,hp,hj,hc⟩ := h1
    have hbound := hseven ht
    have hjbound : 7≤j := by
      simpa only [hword,List.headD_cons] using hbound
    omega
  · exact Or.inr h2

end PhaseSixThirteenTwelveSixteenPeel

/-- Retain the complete original opening result and same-word suffixes.
The full earlier peel accompanies the two remaining sixteen-source states. -/
`;
const proof=` := by
  obtain ⟨${fieldsText}⟩ :=
    returning_phase0_seven_thirteen_twelve_sixteen_sources Q h F7 hrow7

${hseven}
${strongHeader} := by
    intro h16
    obtain ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,hthreeRows⟩ := hsixteen h16
    have hJlower : t=7 → 7≤J.headD 0 := by
      intro ht
      obtain ⟨hw5,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
        hC1word,hD1word,hE1word,hk,h4tail,hC2image,h2tail,hD2r,hD2f,
        hlo,hhi⟩ := hseven ht
      exact hlo
    have htwo := PhaseSixThirteenTwelveSixteenPeel.retain_two_opening_sources
      J N a b m t p j hJword hthreeRows hJlower
    exact ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwo⟩
  exact ⟨${fieldsText},hseven,hsixteen_two⟩

#print axioms PhaseSixThirteenTwelveSixteenPeel.retain_two_opening_sources
#print axioms ${newName}
end UniformCapLeftTailDynamics
`;
const source=raw+header+proof,name='RootEightPhaseSixThirteenTwelveSixteenPeel.lean';
fs.writeFileSync(path.join(out,name),source);
fs.mkdirSync(path.join(out,'support'),{recursive:true});
fs.writeFileSync(path.join(out,'support/RootEightPhaseSixThirteenTwelveSixteenSources.lean'),parent);
fs.writeFileSync(path.join(out,'support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean'),peel);
const reviews=[['phase6_sixteen_env_review.json','p196-runtime/phase6_sixteen_sources_a2f4_independent_review/review.json','5ebcf3ffc321fb6ed96a993d52fa76f52c4984d62b1b1c19cc5ead73fd6f2191'],['phase4_peel_env_review.json','p196-runtime/q4_peel_3f460_independent_review/review.json','dad8eb0c884fa03d92b52e0963cb1193caec913d4b93fabe4e3c57b0bb93eac9']];
fs.mkdirSync(path.join(out,'adopted_reviews'),{recursive:true});
for(const [file,src,pin]of reviews){const s=read(src);if(H(s)!==pin)throw Error('Review pin '+file);fs.writeFileSync(path.join(out,'adopted_reviews',file),s);}
const scan=eval('('+read('provenance/completion35_assembly/scan_complete_headers.js')+')'),parsed=scan(source);
const checks=[];function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
check('Two public endpoint declarations and audits',parsed.headers.length===2&&parsed.audits.length===2);
check('Full original physical header literal prefix',parsed.headers.find(x=>x.name===newName).statement.startsWith(oldHeader.replace(oldName,newName)));
check('All154 original fields retained with two additions',source.includes('  exact ⟨'+fieldsText+',hseven,hsixteen_two⟩'));
check('Reviewed same-word peel bridge copied exactly',source.includes(hseven));
check('Only the t7/head4 state removed',source.includes('m=6 ∧ t=3 ∧ p=3 ∧ j=4 ∧ c=1')&&source.includes('m=15 ∧ t=7 ∧ p=13 ∧ j=9 ∧ c=0'));
check('Terminal4 and actual suffix inlets retained',twoConditional.includes('phase6Residual L 9=F7.tail++[4]')&&twoConditional.includes('exitCarry N ((j+(p+t/10)/10)/10)=1')&&twoConditional.includes('exitCarry L.reverse 0=1'));
check('No forbidden admitted or diagnosed tactic',!/(\bsorry\b|\badmit\b|\bby_contra\b|\brw\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add))/m.test(source));
for(const h of parsed.headers)check('Matching audit '+h.endpoint,parsed.audits.includes(h.endpoint));
const statement={schema:'p196-phase6-sixteen-two-sources-author/v1',status:'SOURCE_COMPLETE_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',module:'P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveSixteenPeel',source_sha256:H(source),source_utf8_bytes:Buffer.byteLength(source),public_endpoints:2,selected_in_completion36:false,old_return_fields:154,new_return_fields:156,scope:'Same original opening words; reuse a2f4 and3f460, no new phase2/4 or carry induction.',result:'F7.head16 retains only (a,b,m,t,p,j,cN)=(7,3,6,3,3,4,1) or(7,3,15,7,13,9,0). Complete original suffix maps and earlier peel remain.',compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,remote_calls:0};
fs.writeFileSync(path.join(out,'endpoint_statements.json'),J(parsed));fs.writeFileSync(path.join(out,'author_report.json'),J(statement));fs.writeFileSync(path.join(out,'author_validation.json'),J({checks,passed:checks.length,execution_context:'LOCAL_NODE_SOURCE_TEXT_GENERATION_AND_METADATA_ONLY'}));
console.log(J({source_sha256:H(source),bytes:Buffer.byteLength(source),endpoints:2,checks:checks.length,selected_in_completion36:false}));
