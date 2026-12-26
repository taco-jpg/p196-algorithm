import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import build from './build_source.mjs';

const dir=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(dir,p),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from(`blob ${b.length}\0`)).update(b).digest('hex')};};
const checks=[];
function check(label,condition,evidence=null){checks.push({label,pass:Boolean(condition),evidence});if(!condition)throw Error(label);}
function equal(label,a,b){check(label,a===b,{actual:typeof a==='string'?pin(a):a,expected:typeof b==='string'?pin(b):b});}
function declaration(s,name){const re=new RegExp('^(?:private )?theorem '+name+'\\b','m');const m=re.exec(s);if(!m)throw Error('missing '+name);const tail=s.slice(m.index);const end=/\n(?=(?:(?:private )?theorem|def|end)\b)/m.exec(tail);return (end?tail.slice(0,end.index+1):tail).replace(/\n+$/,'\n\n');}
function balanced(s){const stack=[];let inString=false,escaped=false,block=0,line=false;for(let i=0;i<s.length;i++){let c=s[i],n=s[i+1];if(line){if(c==='\n')line=false;continue;}if(block){if(c==='/'&&n==='-'){block++;i++;}else if(c==='-'&&n==='/'){block--;i++;}continue;}if(inString){if(escaped)escaped=false;else if(c==='\\')escaped=true;else if(c==='"')inString=false;continue;}if(c==='-'&&n==='-'){line=true;i++;continue;}if(c==='/'&&n==='-'){block++;i++;continue;}if(c==='"'){inString=true;continue;}if('([{'.includes(c))stack.push(c);if(')]}'.includes(c)){if(stack.pop()!=='([{'[')]}'.indexOf(c)])return false;}}return !stack.length&&!inString&&!block;}
function binderNames(s){const names=[];let i=0;while(i<s.length){if(s[i]!=='('&&s[i]!=='{'){i++;continue;}const begin=i,open=s[i],close=open==='('?')':'}';let depth=1;i++;while(i<s.length&&depth){if(s[i]===open)depth++;if(s[i]===close)depth--;i++;}const group=s.slice(begin+1,i-1);let p=0,d=0,colon=-1;for(;p<group.length;p++){if('([{'.includes(group[p]))d++;if(')]}'.includes(group[p]))d--;if(group[p]===':'&&d===0){colon=p;break;}}if(colon<0)throw Error('binder missing colon');names.push(...group.slice(0,colon).trim().split(/\s+/));}return names;}

const c=JSON.parse(read('CONSTRUCTION.json'));
const built=build(c);
const source=read('OneLowTwoBackEightDeparture.lean.txt');
const audit=read('ImportedAudit.lean.txt');
const root=read('context/OneLowTwoBackBoundary.lean.txt');
const cc=read('context/OneTenZeroElevenAdvance.lean.txt');
const foundation=read('context/LychrelDigitSums.lean.txt');
equal('source exact regeneration',built.source,source);
equal('full audit exact regeneration',built.audit,audit);
equal('source pinned SHA256',pin(source).sha256,'c9590baed0414597a356ae509a680a6191cf4e802dfd5efabd4bcc2e828e122b');
equal('audit pinned SHA256',pin(audit).sha256,'004739564d3cb7c376eb4b2af0d029927ddde5f312a8c91270958a166dcd5d5f');
equal('Root source pinned SHA256',pin(root).sha256,'296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb');
equal('cc808 source pinned SHA256',pin(cc).sha256,'b7783e2c844b81d32a47a9e225e57a2dbda95cb8b3e92c7a6264bb9a0239ff7c');
equal('Foundation source pinned SHA256',pin(foundation).sha256,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57');
equal('literal direct imports',JSON.stringify(source.match(/^import .*$/gm)),JSON.stringify(['import P196.Direct196Nongrowth.OneLowTwoBackBoundary']));
equal('Root literal direct imports',JSON.stringify(root.match(/^import .*$/gm)),JSON.stringify(['import P196.Foundations.LychrelDigitSums']));
for(const option of ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']){check('source option '+option,source.includes(option));check('same Root option '+option,root.includes(option));}
for(const [label,text] of [['source',source],['audit',audit]]){check(label+' balanced delimiters',balanced(text));check(label+' terminal LF',text.endsWith('\n'));check(label+' no proof escape',! /\b(?:sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b/.test(text));}
check('source no simp_all',!source.includes('simp_all'));
check('source no induction or new recursion',! /\b(?:induction|termination_by|decreasing_by|partial)\b/.test(source));
equal('three public endpoints',source.match(/^theorem /gm).length,3);
equal('three complete audit examples',audit.match(/^example\b/gm).length,3);
equal('three axiom requests',audit.match(/^#print axioms /gm).length,3);
const names=['actual_low_zero_one_one_back_zero_zero_one','physical_eight_departure','selected_eight_departure'];
const counts=[15,27,32];
for(let n=0;n<3;n++){
  const e=c.endpoints[n],m=built.endpoints[n],b=binderNames(e.args);
  equal('endpoint '+n+' name',e.name,names[n]);
  equal(e.name+' actual binder count',b.length,counts[n]);
  equal(e.name+' binder names',JSON.stringify(b),JSON.stringify(e.argument_names));
  equal(e.name+' metadata count',m.argument_count,counts[n]);
  check(e.name+' complete literal source header',source.includes('theorem '+e.name+'\n'+e.args+' :\n'+e.conclusion+' := by\n'));
  check(e.name+' complete literal audit example',audit.includes(m.type_example));
  check(e.name+' complete qualified call',m.type_example.includes(c.module+'.'+e.name+' '+e.argument_names.join(' ')));
  check(e.name+' axiom request',audit.includes('#print axioms '+c.module+'.'+e.name+'\n'));
  for(const d of Object.keys(c.definitions).concat('BoundaryRows'))check(e.name+' expanded conclusion omits '+d,!new RegExp('\\b'+d+'\\b').test(m.fully_expanded_conclusion));
  check(e.name+' no new choice witness',! /Classical\.choose|Exists\.choose/.test(e.proof));
}
for(const n of c.copied_helper_order){const ctx=['back_equation','growth_identity'].includes(n)?root:cc;equal('literal private helper '+n,c.copied_helpers[n],declaration(ctx,n));equal('assembled helper '+n,declaration(source,n),declaration(ctx,n));}
const rootDef=root.slice(root.indexOf('def BoundaryRows '),root.indexOf('\nprivate theorem',root.indexOf('def BoundaryRows ')));
check('exact Root seven-row definition',rootDef.includes(c.root_boundary_definition.body));
for(const n of ['folded_emission_no_overflow','carry_bounded','column_equation','nextWidth','admissible_next','folded_carry_transition','next_column_overflow_interior'])check('Foundation API exists '+n,new RegExp('\\b'+n+'\\b').test(foundation));
for(const n of ['actual_boundary_rows','actual_matched_eight_strict','selected_boundary_rows'])check('exact Root API declaration '+n,new RegExp('^theorem '+n+'\\b','m').test(root));
check('Root U8 strict nine-field tuple preserved',declaration(root,'actual_matched_eight_strict').includes('exact Or.inl ⟨hX,hY,hZ,hE,hT,hP,hOU,hOT,hOR⟩'));
check('Root R-back projection is sixth field',c.endpoints[2].proof.includes('exact h.2.2.2.2.2.1'));

const rows=[[3,6,14,9,0,1,0],[3,6,14,10,0,1,1],[3,7,15,11,1,0,0],[3,7,16,14,1,1,1]];
for(let n=0;n<rows.length;n++){
  const [x,y,z,q,eta,theta,phi]=rows[n],tag='supplied row '+(n+1)+' ';
  check(tag+'U emission',y===x%10+(x+eta)%10);
  check(tag+'T emission',z===(y+1)%10+(y+theta)%10);
  check(tag+'R emission',q===(z+1)%10+(z+phi)%10);
  check(tag+'U reflected carry',Math.floor((x+eta)/10)===0);
  check(tag+'T reflected carry',Math.floor((y+theta)/10)===0);
  check(tag+'R reflected carry',Math.floor((z+phi)/10)===1);
  check(tag+'outgoing lows001',Math.floor(x/10)===0&&Math.floor((y+1)/10)===0&&Math.floor((z+1)/10)===1);
  const literal=`(x=${x} ∧ y=${y} ∧ z=${z} ∧ q=${q} ∧ eta=${eta} ∧ theta=${theta} ∧ phi=${phi})`;
  check(tag+'literal row retained',c.definitions.DepartureRows.body.includes(literal));
  check(tag+'Q in selected cover',[9,10,11,14].includes(q));
  check(tag+'inner bits retained',[eta,theta,phi].every(b=>b===0||b===1));
}
equal('only strict supplied row',JSON.stringify(rows.filter(r=>r[3]===9)),JSON.stringify([rows[0]]));
equal('all selected supplied rows',JSON.stringify(rows.filter(r=>r[3]!==9)),JSON.stringify(rows.slice(1)));
check('deductive scalar explicit top split',declaration(source,'departure_scalar').includes('by_cases hYNine : y=9'));
check('deductive scalar reflected wrap split',declaration(source,'departure_scalar').includes('by_cases hZNine : z=9'));
check('deductive scalar four Q cases',declaration(source,'departure_scalar').includes('rcases hCover with h9 | h10 | h11 | h14'));
check('deductive scalar no finite census',! /interval_cases|decide\s*\+|native_decide|fin_cases/.test(declaration(source,'departure_scalar')));

const phy=c.endpoints[1],sel=c.endpoints[2];
for(const text of [
  'hPrevious : e (i-1)=8+9*carry e (E-(i-1))',
  'hMatched : carry e i=carry e (E-(i-1))',
  'hNextRoom : i+1<E',
  'Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14'
])check('physical explicit contract '+text,phy.args.includes(text));
for(const text of [
  'hFirst : u 0=1','hStart : start≤i','hBetween : i≤selected','hSelectedL : selected<L',
  'Q selected=10 ∨ Q selected=11 ∨ Q selected=14',
  'hPrefix : ∀ j, start≤j → j<selected'
])check('selected explicit contract '+text,sel.args.includes(text));
check('selected has no added next-room premise',!sel.args.includes('hNextRoom'));
check('selected has no added following-Q premise',!sel.args.includes('hNextCover'));
check('selected has no added R-low1 premise',!sel.args.includes('hRLow'));
check('original first coefficient is an existing cc808 premise',cc.includes('(hFirst : u 0=1)'));
check('cc808 existing matched E frame',cc.includes('e k=8+9*carry e (E-k)'));
check('cc808 existing matching outgoing E cut',cc.includes('carry e (k+1)=carry e (E-k)'));
check('cc808 existing controlled-fourteen predicate',cc.includes('def ElevenControlledFourteen'));
const ancestor=c.definitions.EightAncestor.body;
for(const text of ['e i=0','e i=9','carry e (E-(i+1))=1','e (i-1)=17','carry e (E-(i-1))=1','carry e i=1'])check('ancestor retains '+text,ancestor.includes(text));
const prof=c.definitions.EightDepartureProfile.body;
for(const text of ['EightAncestor e E i','DepartureRows (u k)','e k=3+9*carry e (E-k)','carry e (k+1)=carry e (E-k)','e k=3','e k=12','e i=9 → e k=12'])check('physical profile retains '+text,prof.includes(text));
const progress=c.definitions.EightSelectedProgress.body;
for(const text of ['BoundaryRows (u i)','Q selected=10 ∨ Q selected=11 ∨ Q selected=14','∀ j, start≤j → j<selected → Q j=9','i=selected','i<selected','k≤selected','k<E','selected-k<selected-i','EightDepartureProfile e u E L i','k<selected','k=selected','DepartureSelectedRows'])check('selected progress retains '+text,progress.includes(text));
check('selected progress introduces no existential replacement witness',!progress.includes('∃'));
check('current selected equality explicitly handled',sel.proof.includes('by_cases hEqual : i=selected'));
check('following selected equality explicitly handled',sel.proof.includes('by_cases hNextEqual : i+1=selected'));
check('complete physical result preserved before projection',sel.proof.includes('have hFull := hDeparture'));
check('full physical result returned',sel.proof.includes('hRank,hFull,hPosition'));
check('following row is twelfth of twenty fields',sel.proof.includes('⟨_,_,_,_,_,_,_,_,_,_,_,hFollowing,_,_,_,_,_,_,_,_⟩'));
const room=declaration(source,'following_room');
check('room uses existing first coefficient lemma',room.includes('first_one_r_low_one u L hu'));
check('room derives reflected index1',room.includes('have hIndex : L-(i+1)=1 := by omega'));
check('room uses actual R reflected carry',room.includes('rw [hIndex,hRLow] at hRBack'));
const first=declaration(source,'first_one_r_low_one');
check('first-coefficient room bounds T0',first.includes('have hTBound : T 0≤3'));
check('first-coefficient room bounds R0',first.includes('have hRBound : R 0≤7'));
check('first-coefficient room concludes actual carry',first.includes('change (R 0+0)/10=0'));
check('next index subtraction normalized explicitly',phy.proof.includes('have hIndex : (i+1)-1=i := by omega'));
check('base0 c3 exact existing helper composition',phy.proof.includes('matched_e_step e E (i+1) 0 3 he'));
check('E9 inner1 propagates to E12',phy.proof.includes('have hBackOne : carry e (E-(i+1))=1 := hZero.2.2 hE9'));
check('all new width proofs use explicit if_pos',!source.includes('by simp [nextWidth'));
equal('source options copied without new resource option',JSON.stringify(source.match(/^set_option .*$/gm)),JSON.stringify(root.match(/^set_option .*$/gm)));

const findings=[
  ['scope','This author check is static and reproducible. No Lean process, checker process, provider-original request, ref mutation, or theorem admission is performed.'],
  ['overlap','Exact adjacent low010/back001, low011/back000, low011/back100 and low001/back111 suppliers do not match the new low011/back001 point. No older table is substituted merely from matching digits.'],
  ['source reuse','Two Root helpers and three cc808 helpers are byte-literal declaration copies including their existing proof bodies. The cc808 copies retain source-only provenance.'],
  ['lower coefficient','Actual reflected U carry0 forces x+eta<10. Consequently the first emission is y=2*x+eta.'],
  ['T boundary','Reflected T carry0 gives y≤9. The y=9 boundary forces z=9 and q=0, incompatible with the required cover.'],
  ['R boundary','For y≤8, z=2*y+1+theta. Reflected R carry1 gives 9≤z≤18; z=9 again forces q=0.'],
  ['four rows','The remaining linear equation q+20=2*z+1+phi and the four exact Q alternatives produce precisely the four written rows. The executable checker evaluates only these four supplied rows, without enumerating assignments.'],
  ['low outputs','All four successor rows have outgoing U/T/R lows001. Strict Q9 has reflected successors010.'],
  ['E zero balance','The matched preceding E8/17 frame plus U_i8 gives e_i+Eback_i=10*Elow_(i+1). Both e_i0 and e_i9 remain.'],
  ['E9 correlation','The e_i9 arm retains Eback_i1, Einner_i1, outgoing Elow1, previous E17, previous Eback1 and current Elow1.'],
  ['E successor','The actual next U3 and matched base0 input reuse matched_e_step with c3, giving E_(i+1)=3+9*Eback and matching next low/back.'],
  ['E12 correlation','Current E_i9 already fixes the next Eback1, so that arm specifically gives E_(i+1)12. E_i0 retains E3 or E12.'],
  ['physical room','The standalone physical endpoint explicitly requires i+1<E. It makes no unjustified room inference from i<E alone.'],
  ['selected room','The selected endpoint derives i+1<E using original u0=1, which yields actual R-low1=0. A boundary collision i+1=E would identify the retained R-back1 with this zero carry.'],
  ['equality cases','Current i=selected and following i+1=selected are both explicit and retain all three selected Q alternatives10/11/14.'],
  ['same selected','No new existential index or choice operation is introduced. The exact supplied selected exit and its complete Q9 prefix are returned. Existing n and ordered pairs stay in the surrounding cc808 parent; no new actual13 wrapper is claimed.'],
  ['strict progress','In the strict branch the same selected rank decreases by one: selected-(i+1)<selected-i. This is a one-step statement, not a closed recurrence.'],
  ['remaining frontier','The only continuing next-Q9 row is U3/T6/R14 with next low001/back010 and matched E3/12. These ports differ from Root two-nine low100/back011. No fixed selected-exit distance or return is asserted.'],
  ['status','Root boundary native success was reported by its owner; this source packet does not reacquire or independently admit that original run. The new three endpoints remain uncompiled.']
];
const inputs={source:pin(source),audit:pin(audit),construction:pin(read('CONSTRUCTION.json')),builder:pin(read('build_source.mjs')),root_source:pin(root),cc808_source:pin(cc),foundation_source:pin(foundation)};
const report={schema:'p196-author-static-source-review-v1',module:c.module,verdict:'PASS_STATIC_AUTHOR_CHECKS',checks_passed:checks.length,checks,mathematical_api_findings:findings.map(([subject,finding],i)=>({id:i+1,subject,finding})),finding_count:findings.length,endpoint_count:3,endpoint_arguments:counts,endpoint_metadata:built.endpoints,inputs,execution:{data_only_node:true,lean_processes:0,checker_processes:0,provider_original_requests:0,ref_mutations:0,theorem_admissions:0},recovery:{functions_runtime_replaced:true,prior_unsaved_checker_result_not_claimed:true,complete_source_audit_construction_builder_recovered_from_exact_local_files:true},limitations:['Static checks do not establish Lean elaboration or kernel acceptance.','The four supplied rows are evaluated; no exhaustive assignment search is performed.','Underlying Root native receipt/admission is not independently re-collected here.']};
fs.writeFileSync(path.join(dir,'AUTHOR_CHECKS.json'),JSON.stringify(report,null,2)+'\n');
fs.writeFileSync(path.join(dir,'ENDPOINTS.json'),JSON.stringify({schema:'p196-source-endpoints-v1',module:c.module,status:'source-only-native-pending',source:pin(source),audit:pin(audit),imports:['P196.Direct196Nongrowth.OneLowTwoBackBoundary'],full_endpoint_count:3,endpoints:built.endpoints},null,2)+'\n');
console.log(JSON.stringify({verdict:report.verdict,checks:checks.length,findings:findings.length,source:pin(source),audit:pin(audit),report:pin(JSON.stringify(report,null,2)+'\n')}));
