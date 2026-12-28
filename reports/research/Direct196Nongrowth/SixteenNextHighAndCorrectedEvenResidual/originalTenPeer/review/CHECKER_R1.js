"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],callRecords=[],scalarRecords=[];
function ck(p,label,detail){checks.push({label,pass:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(label);}
function eq(a,b,label){ck(a===b,label,a===b?undefined:{actual:a,expected:b});}
const norm=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g," ").trim();
function add(a,b,k=1){const r={...a};for(const[n,v]of Object.entries(b))r[n]=(r[n]||0)+k*v;for(const n of Object.keys(r))if(r[n]===0)delete r[n];return r;}
function same(a,b){return [...new Set([...Object.keys(a),...Object.keys(b)])].every(k=>(a[k]||0)===(b[k]||0));}
function mul(a,b){const av=Object.keys(a).filter(k=>k!=="_"),bv=Object.keys(b).filter(k=>k!=="_");if(av.length&&bv.length)throw Error("nonlinear scalar");const c=av.length?b._||0:a._||0,p=av.length?a:b;const out={};for(const[k,v]of Object.entries(p))if(v*c)out[k]=v*c;return out;}
function affine(s,vars){
 const tok=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];eq(tok.join(""),s.replace(/\s/g,""),"affine tokens "+s);let p=0;
 function atom(){const t=tok[p++];if(t==="("){const x=expr();if(tok[p++]!==")")throw Error("scalar paren");return x;}if(/^\d+$/.test(t))return Number(t)?{_:Number(t)}:{};if(!vars.includes(t))throw Error("unknown scalar "+t);return {[t]:1};}
 function term(){let x=atom();while(tok[p]==="*"){p++;x=mul(x,atom());}return x;}
 function expr(){let x=term();while(tok[p]==="+"){p++;x=add(x,term());}return x;}
 const out=expr();eq(p,tok.length,"scalar expression fully consumed");return out;
}
function prop(s,vars){s=norm(s);if(s.includes("≠"))return {logical:s,facts:[]};const m=/^(.*?)\s*(≤|=)\s*(.*?)$/.exec(s);if(!m)throw Error("scalar relation "+s);const l=affine(m[1],vars),r=affine(m[3],vars);return {facts:m[2]==="≤"?[add(r,l,-1)]:[add(l,r,-1),add(r,l,-1)]};}
function unwrap(s){s=s.trim();while(s[0]==="("){let n=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;if(s[i]===")"&&--n===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=unwrap(s);let stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};for(let i=0;i<s.length;i++){if(!stack.length&&s.startsWith(token,i))return[s.slice(0,i).trim(),s.slice(i+token.length).trim()];const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("logic delimiter");}return null;}
function project(s,path){for(const p of path){const z=split(s,"∧");if(!z)throw Error("projection");s=z[p-1];}return unwrap(s);}
function conjunctions(s){s=unwrap(s);if(/^[∀∃]/.test(s)||split(s,"→"))return[s];const z=split(s,"∧");return z?[unwrap(z[0]),...conjunctions(z[1])]:[s];}
function readArgs(src,pos,n){let i=pos;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};while(out.length<n){while(/\s/.test(src[i]||""))i++;const b=i;if("([{⟨".includes(src[i])){const stack=[src[i++]];while(stack.length){const c=src[i++];if(c===undefined)throw Error("argument EOF");if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("argument brackets");}}else{const m=/^[A-Za-z_0-9][A-Za-z_0-9.']*/.exec(src.slice(i));if(!m)throw Error("argument token");i+=m[0].length;}out.push(src.slice(b,i));}return out;}
function call(c,src=input.source){const m=src.indexOf(c.marker);ck(m>=0,c.label+" marker");const p=src.indexOf(c.target,m);ck(p>=0,c.label+" target");const args=readArgs(src,p+c.target.length,c.args.length);args.forEach((x,i)=>eq(norm(x),norm(c.args[i]),c.label+" operand "+(i+1)));callRecords.push({...c,actual_args:args,arity:args.length});}

const B=input.bodies, compact=s=>norm(s).replace(/\s/g,"");
function defBody(s,name){const d=U.decl(s,name),i=d.indexOf(":=");if(i<0)throw Error("definition "+name);return norm(d.slice(i+2).split(/\n(?:structure|abbrev)\b/)[0]);}
function arrowChain(s){const premises=[];let z;while((z=split(s,"→"))){premises.push(unwrap(z[0]));s=z[1];}return{premises,conclusion:unwrap(s)};}
function historyShape(s){const z=split(s,"∧");if(!z)throw Error("outer history");const ex=unwrap(z[1]),i=ex.indexOf(",");if(i<0)throw Error("history binders");return{head:z[0],binder:ex.slice(0,i),fields:conjunctions(ex.slice(i+1))};}
function haveType(s,name){const at=s.indexOf("have "+name+" :");if(at<0)throw Error("typed have "+name);return U.signature(s.slice(at).replace(/^have /,"theorem "),name).returnType;}
function groupTypes(sig){const out={};for(const g of sig.groups){const t=g.slice(1,-1),i=t.indexOf(":");for(const n of t.slice(0,i).trim().split(/\s+/))out[n]=t.slice(i+1).trim();}return out;}
function sameText(a,b,label){eq(compact(unwrap(a)),compact(unwrap(b)),label);}
function has(s,x,label){ck(norm(s).includes(norm(x)),label);}
function qAlias(s){return s.replace(/\bQ u L\b/g,"nextColumns (R u L) L");}
function literalChunk(s,start,end){const i=s.indexOf(start);if(i<0)throw Error("chunk start "+start);const j=s.indexOf(end,i+start.length);if(j<0)throw Error("chunk end "+end);return s.slice(i,j);}
function structBody(s,name){const m=new RegExp("^structure "+name+"\\b","m").exec(s);if(!m)throw Error("structure "+name);const tail=s.slice(m.index);const n=/\n(?:structure|def|theorem|private theorem|end|#print)\b/.exec(tail);return norm(n?tail.slice(0,n.index):tail);}

for(const[k,s]of Object.entries(B)){const v=H.textPin(s);for(const f of["bytes","sha256","git_blob"])eq(v[f],input.pins[k][f],k+" exact "+f);}
for(const[k,r]of Object.entries(input.records)){const v=H.textPin(r.raw);for(const f of["bytes","sha256","git_blob"])eq(v[f],r.pin[f],k+" exact "+f);eq(r.whole_readback,true,k+" whole readback");}
eq(input.pins.globalSource.git_blob,"5bdcd2418159e8b85b44c38588d9c0e71b16ce2b","selected source");
eq(input.pins.globalAudit.git_blob,"704d6d9dfa8207541d15126641fa8dd8538d9f5a","selected audit");
const target="global_not_nine_fifteen_seventeen_ten_profiles",module="Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles";
const s=U.signature(B.globalSource,target),audit=U.signature(B.globalAudit,"","example");
const old=U.signature(B.parent,"global_not_nine_fifteen_seventeen_correlations");
const ten=U.signature(B.tenSource,"growing_seventeen_fourth_profiles");
eq(s.names.length,8,"full original8");
eq(JSON.stringify(s.names),JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]),"exact eight callers");
sameText(s.binderText,old.binderText,"unchanged parent domain");
sameText(audit.source_type,s.source_type,"whole applied audit type");
eq((B.globalSource.match(/^theorem /gm)||[]).length,1,"one public theorem");
eq((B.globalSource.match(/^def /gm)||[]).length,1,"one conclusion predicate");
eq((B.globalAudit.match(/^example\b/gm)||[]).length,1,"one complete imported example");
eq((B.globalSource.match(/^#print axioms /gm)||[]).length,1,"one source query");
eq((B.globalAudit.match(/^#print axioms /gm)||[]).length,1,"one imported query");
has(B.globalSource,"namespace "+module,"exact source namespace");
has(B.globalAudit,"#print axioms "+module+"."+target,"fully qualified imported query");
eq(JSON.stringify(B.globalSource.match(/^import .+$/gm)),JSON.stringify(["import P196.Direct196Nongrowth.K3NotNineFifteenSeventeenCorrelations","import P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles"]),"exact two imports");
eq(JSON.stringify(B.globalAudit.match(/^import .+$/gm)),JSON.stringify(["import P196.Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles"]),"audit imports selected module");
for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has(B.globalSource,option,"source option "+option);
ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(norm(B.globalSource).replace(/#print axioms [A-Za-z_.]+/g,"")),"no source hole/custom axiom/native tactic");
const prior=historyShape(old.returnType),cur=historyShape(s.returnType);
eq(prior.fields.length,7,"seven closed parent history fields");
eq(cur.fields.length,8,"one added conditional field only");
sameText(cur.head,prior.head,"complete ExistingHeadRefinement retained");
sameText(cur.binder,prior.binder,"same existential predecessor p,L");
prior.fields.forEach((v,i)=>sameText(cur.fields[i],v,"whole parent field "+i));
const branch=arrowChain(cur.fields[7]),priorBranch=arrowChain(prior.fields[6]);
eq(branch.premises.length,8,"new conclusion retains eight conditional inlets");
branch.premises.forEach((v,i)=>sameText(v,priorBranch.premises[i],"same conditional inlet "+i));
sameText(branch.conclusion,"∃ q : Original24Inputs (t - 6), q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧ CorrelatedOriginal24History q ∧ SevenEightCorrelation q ∧ SeventeenTenProfiles (columnSum p L) L ∧ (∀ i, i < ell → nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)","same q carries whole correlation plus ten profiles and bounded E map");
has(B.globalSource,"obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch⟩ := global_not_nine_fifteen_seventeen_correlations t ell W d e g hCommon hK3","same parent witness obtained once");
has(B.globalSource,"refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, ?_⟩","whole parent assembled literally before new branch");
has(B.globalSource,"obtain ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight⟩ := hCorrelationBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen","q comes from same parent branch");
has(B.globalSource,"exact ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight, hTen, hEMap⟩","same q returned without reselection");
ck(!/\bcanonical_exists\b/.test(B.globalSource),"no new predecessor or original24 row selection");
const pb=JSON.parse(input.records.parent_binding.raw),pc=JSON.parse(input.records.parent_complete.raw);
eq(pb.selected.finalSource.git_blob,input.pins.parent.git_blob,"closed479 exact parent source");
eq(pb.selected.finalAudit.git_blob,input.pins.parentAudit.git_blob,"closed479 exact parent audit");
eq(pb.combined_review.checks,479,"prior479 remains combined");
eq(pb.combined_review.findings,16,"prior16 findings remain combined");
eq(pc.report.git_blob,pb.report.git_blob,"prior complete/report binding");
const rc=JSON.parse(input.records.root_full18_complete.raw),rr=JSON.parse(input.records.root_full18_report.raw),res=JSON.parse(input.records.root_full18_resolution.raw);
eq(rc.selected.full18,input.pins.tenSource.git_blob,"exact Root-reviewed full18 source");
eq(rc.selected.full18Audit,input.pins.tenAudit.git_blob,"exact Root-reviewed full18 audit");
eq(rc.counts.peer,74,"Root74 source peer reused");
eq(rc.findings.peer,10,"Root10 findings reused");
eq(rr.status,"PASS_SOURCE_ONLY","Root full18 source-only receipt");
eq(res.status,"RESOLVED_REVIEWER_LEADING_ARITY","Root reader correction retained");
eq(res.checks.length,4,"four targeted arity resolution checks retained");
ck(res.checks.every(x=>x.pass),"all four targeted resolution checks passed");
eq(res.sourceEdits,0,"Root source unchanged");
eq(res.fullComparisonReplays,0,"Root old suite not replayed");
eq(input.historical.root_author_input_parent_label,"388_ACTIVE","historical pending parent label preserved");
ck(input.scope.authored_dependency_disclosure.includes("Support388 authored full18 and local17"),"authorship disclosed");
for(const c of input.calls)call(c,B[c.source]);
eq(callRecords.length,15,"fourteen source applications plus imported audit");
eq(callRecords.reduce((n,c)=>n+c.args.length,0),88,"88 explicit source/audit operands");

const earlier=defBody(B.earlierHistory,"EarlierHistory").replace(/^let u := columnSum p L\s*/,"");
const ef=conjunctions(earlier);
eq(ef.length,8,"EarlierHistory exact eight fields");
sameText(ef[0],"Canonical (orbit 196 (t - 6)) p L","same time t-6 canonical row");
sameText(ef[1],"29 ≤ L","internal width29");
sameText(ef[2],"(iterPairs u L 3).1 = W","same three-step actual width");
sameText(ef[3],"(∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i)","same finite actual G map");
const tail=arrowChain(ef[7]);
eq(tail.premises.length,4,"history tail exact four inlets");
sameText(project(tail.conclusion,[2,1]),"columnSum g W 1 = 2 → ThreeZeroPrefix u L","history tail prefix projection");
const oldBranch=arrowChain(prior.fields[1]);
sameText(project(oldBranch.conclusion,[1,1,1,1,1,1,1]),"FifteenContinuation (columnSum p L) L","seven first projections retain same continuation");
has(B.globalSource,"have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1","source uses exact seven-fold continuation projection");
const cont=conjunctions(defBody(B.fourthProfiles,"FifteenContinuation"));
sameText(cont[0],"carry u 4 = 1","continuation lower U4one");
sameText(cont[1],"carry (R u L) 4 = 0","continuation lower R4zero");
const fut=conjunctions(defBody(B.future,"ElevenFuture"));
eq(fut.length,14,"same future fourteen fields");
sameText(fut[12],"carry (T u L) 4 = 0","future thirteenth field lower T4zero");
sameText(haveType(B.globalSource,"hLow"),"carry u 4 = 1 ∧ carry (T u L) 4 = 0 ∧ carry (R u L) 4 = 0","derived current lower100");
const cases=split(fut[13],"∨");ck(!!cases,"two retained actual reflected branches");
const caseA=conjunctions(cases[0]),caseB=conjunctions(cases[1]);
eq(caseA.length,5,"first actual reflected branch five fields");eq(caseB.length,6,"second actual reflected branch six fields");
sameText(caseA[0],"carry u (L - 4) = 0","first branch U reflected zero");
sameText(caseA[1],"carry (T u L) (L - 4) = 1","first branch T reflected one");
sameText(caseA[4],"Q u L 3 = 16 + carry (R u L) (L - 4)","first branch exact Q3 reflected relation");
sameText(caseB[5],"Q u L 3 = 18","second branch incompatible with Q3seventeen");
sameText(haveType(B.globalSource,"hReflected"),"carry u (L - 4) = 0 ∧ carry (T u L) (L - 4) = 1 ∧ carry (R u L) (L - 4) = 1","derived reflected011 with explicit indices");
has(B.globalSource,"rcases hCases with ⟨hU, hTBack, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ · exact ⟨hU, hTBack, by omega⟩ · omega","actual branch chosen solely by Q3seventeen");
const prefix=conjunctions(defBody(B.earlierHistory,"ThreeZeroPrefix"));
eq(prefix.length,8,"ThreeZeroPrefix eight fields");
const alternatives=split(prefix[7],"∨");ck(!!alternatives,"two exact U2 alternatives");
sameText(project(alternatives[0],[2,2,2,1]),"Q u L 2 = 7","U2fifteen branch Q2seven");
sameText(project(alternatives[1],[1]),"u 2 = 16","alternative contradicts retained U2fifteen");
has(B.globalSource,"rcases hEither with hA | hB · exact hA.2.2.2.1 · have hx := hB.1 omega","prefix selection uses exact retained columns");

sameText(defBody(B.outerSupport,"T"),"nextColumns U L","T alias same width");
sameText(defBody(B.outerSupport,"R"),"nextColumns (T U L) L","R alias same width");
sameText(defBody(B.outerSupport,"Q"),"nextColumns (R U L) L","Q alias is the full18 growing G row");
sameText(U.signature(B.foundation,"canonical_admissible").source_type,
 "(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)","Foundation canonical admissibility full4");
sameText(U.signature(B.foundation,"admissible_next").source_type,
 "(q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Admissible (nextWidth q L) (nextColumns q L)","Foundation next admissibility full3");
sameText(defBody(B.foundation,"nextWidth"),"if carry q L = 0 then L else L + 1","width transition definition");
has(B.globalSource,"simpa only [T, nextWidth, hcU, if_true] using NormalizationBridge.admissible_next u L hu","T admissibility width reduced by SAME U clock");
has(B.globalSource,"simpa only [R, nextWidth, hcT, if_true] using NormalizationBridge.admissible_next (T u L) L hT","R admissibility width reduced by SAME T clock");
has(B.globalSource,"have hCT : carry (nextColumns u L) L = 0 := hcT","literal T clock alias");
has(B.globalSource,"have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR","literal R clock alias");
has(B.globalSource,"simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]","three-step width computation retains all three clocks");
sameText(haveType(B.globalSource,"hWL"),"W = L","same G width conclusion");
sameText(haveType(B.globalSource,"hQMap"),"∀ i, i < L → Q u L i = columnSum g W i","finite map only below L");
has(B.globalSource,"have hm := hMap i (by omega) simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm","bounded actual iterPairs output reduction");
const k3=conjunctions(defBody(B.originalSpec,"K3NotNine"));
eq(k3.length,7,"original K3NotNine retains all seven fields");
sameText(k3[2],"Canonical (orbit 196 (T - 3)) G W","same actual growth input");
sameText(k3[3],"carry (columnSum G W) W = 1","actual G terminal growth");
sameText(k3[5],"OneNineClockProfiledRun T ell 3 W D E G","selected three-step profiled frame");
has(B.globalSource,"rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩","same original seven-field destruction");
has(B.globalSource,"simpa only [hWL] using hgrow","actual growth uses W=L");
sameText(U.signature(B.foundation,"carry_congr_upto").source_type,
 "(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, i ≤ L → carry q i = carry r i","carry congruence includes terminal boundary");
sameText(U.signature(B.foundation,"extended_congr_upto").source_type,
 "(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, extended q L i = extended r L i","extended congruence needs finite equality only");
sameText(U.signature(B.foundation,"output_congr_upto").source_type,
 "(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, i < L → output q i = output r i","ordinary output congruence remains bounded");
sameText(defBody(B.foundation,"extended"),"if i < L then output q i else carry q L","extended tail is actual terminal carry");
sameText(defBody(B.foundation,"nextColumns"),"if carry q L = 0 then columnSum (output q) L i else columnSum (extended q L) (L + 1) i","exact two nextColumns formulas");
sameText(defBody(B.foundation,"columnSum"),"d i + reflected d L i","exact columnSum");
sameText(defBody(B.foundation,"reflected"),"d (L - 1 - i)","exact reflected index");

sameText(haveType(B.globalSource,"hGrowG"),"carry (Q u L) L = 1","terminal growth transported at inclusive L");
sameText(haveType(B.globalSource,"hPrefixG"),"Q u L 0 = 11 ∧ Q u L 1 = 2 ∧ Q u L 2 = 7 ∧ Q u L 3 = 17","actual G prefix112717");
sameText(haveType(B.globalSource,"hNextG"),"∀ i, nextColumns (Q u L) L i = nextColumns (columnSum g W) L i","extended successor equality global without original tail equality");
has(B.globalSource,"simp only [nextColumns, hGrowG, hGrowActual, Nat.one_ne_zero, if_false, columnSum, reflected]","hNextG uses growing formula");
has(B.globalSource,"rw [extended_congr_upto (Q u L) (columnSum g W) L hQMap i, extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)]","two extended reflected/current instances");
sameText(haveType(B.globalSource,"hWidthE"),"L + 1 = ell","growth E width is one larger");
sameText(haveType(B.globalSource,"hEMap"),"∀ i, i < ell → a i = columnSum e ell i","actual E equality remains bounded");
has(B.globalSource,"let a := nextColumns (Q u L) L","same growing successor a");
has(B.globalSource,"apply (hNextG i).trans simpa only [hWL] using hfull.previous.original.entry.incoming_columns i hi","actual E map exact SAME incoming map");
has(structBody(B.clockFrontier,"OneNineClockProfiledRun"),"previous : OneNineEntryProfiledRun t L k W d e g","first exact record projection");
has(structBody(B.oneNineEntryFrontier,"OneNineEntryProfiledRun"),"original : StrongEntryProfiledRun t L k W d e g","second exact record projection");
has(structBody(B.strongEntryFrontier,"StrongEntryProfiledRun"),"entry : EntryFrontier.EntryProfiledRun t L k W d e g","third exact record projection");
const entry=structBody(B.entryFrontier,"EntryProfiledRun");
has(entry,"full : FullProfiledRun t L k d e","same full profiled record");
has(entry,"incoming_width : W + 1 = L","exact incoming width projection");
has(entry,"incoming_columns : ∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i","bounded original incoming columns");
has(structBody(B.fullProfiled,"FullProfiledRun"),"profiled : ProfiledRun t L k d e","same profiled record");
const profile=structBody(B.profiledFrontier,"ProfiledRun");
has(profile,"run : NongrowthRun t L k d e","same run clock");
has(profile,"three : k = 3 → ThreeProfile L e","guard uses exact k=3");
const lc=U.signature(B.globalFrontier,"NongrowthRun.literal_carries");
eq(lc.names.length,6,"literal_carries five leading operands plus receiver");
sameText(project(lc.returnType,[1]),"carry (columnSum e L) L = 0","actual nongrowth is first literal-clock field");
sameText(haveType(B.globalSource,"hCa"),"carry a ell = 0","E alias terminal zero transported");
has(B.globalSource,"(hCarryMap ell (Nat.le_refl ell)).trans hCE","E terminal boundary included");
sameText(haveType(B.globalSource,"hNextMap"),"∀ i, i < ell → nextColumns a ell i = nextColumns (columnSum e ell) ell i","next E coefficient map bounded at exact ell");
has(B.globalSource,"simp only [nextColumns, hCa, hCE, if_true]","next E uses nongrowing formula only after actual zero clock");
has(B.globalSource,"change output a i + output a (ell - 1 - i) = output (columnSum e ell) i + output (columnSum e ell) (ell - 1 - i)","both nongrowing output terms use same width");
sameText(haveType(B.globalSource,"hReflectedIndex"),"ell - 1 - i < ell","reflected output is inside width");

const three=defBody(B.profiledFrontier,"ThreeProfile");
has(three,"∀ i, i < L → DoubleLowGuard (columnSum e L i) (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i)) (carry (nextColumns (columnSum e L) L) i + carry (nextColumns (columnSum e L) L) (L - 1 - i))","profile supplies literal E/Q guard at every in-range index");
has(B.globalSource,"have hProfiled := hfull.previous.original.entry.full.profiled","same inherited profile path");
has(B.globalSource,"have hProfile4 := hProfiled.three (by rfl) 4 (by omega)","three-profile specialized only at current four");
sameText(haveType(B.globalSource,"hIndex4"),"ell - 1 - 4 = ell - 5","guard reflected index normalization");
sameText(haveType(B.globalSource,"hGuardE"),
 "DoubleLowGuard (columnSum e ell 4) (carry (columnSum e ell) 4 + carry (columnSum e ell) (ell - 5)) (carry (nextColumns (columnSum e ell) ell) 4 + carry (nextColumns (columnSum e ell) ell) (ell - 5))","exact actual guard with ordinary and reflected E/Q carries");
has(B.globalSource,"simpa only [hIndex4] using hProfile4.1","actual first profile field only");
sameText(haveType(B.globalSource,"hGuardA"),
 "DoubleLowGuard (a 4) (carry a 4 + carry a (ell - 5)) (carry (nextColumns a ell) 4 + carry (nextColumns a ell) (ell - 5))","transported guard keeps both free carry sums");
has(B.globalSource,"rw [hEMap 4 (by omega), hCarryMap 4 (by omega), hCarryMap (ell - 5) (by omega), hQCarryMap 4 (by omega), hQCarryMap (ell - 5) (by omega)] exact hGuardE","all five actual guard equalities applied");
has(B.globalSource,"simpa only [a, hWidthE] using hGuardA","exact ell=L+1 transport");
eq(ten.names.length,18,"reused full18 total domain");
const inst=ty=>U.replaceNames(ty,{v:"(T u L)",r:"(R u L)"});
const ty=groupTypes(ten);
for(const [provider,local]of[["hu","hu"],["hv","hT"],["hr","hR"],["hLow","hLow"],["hReflected","hReflected"],["hGrowG","hGrowG"],["hPrefixG","hPrefixG"],["hGuard","hGuard"]]){
 sameText(qAlias(haveType(B.globalSource,local)),inst(ty[provider]),"full18 "+provider+" exact instantiated type");
}
sameText(ty.hRoom,"4 < L","supplier strict room");
sameText(inst(ty.hUV),"(T u L) 4 = nextColumns u L 4","first map supplied by definitional rfl");
sameText(inst(ty.hVR),"(R u L) 4 = nextColumns (T u L) L 4","second map supplied by definitional rfl");
for(const[n,expected]of[["hUNg","carry u L = 0"],["hVNg","carry (T u L) L = 0"],["hRNg","carry (R u L) L = 0"]])sameText(inst(ty[n]),expected,"same terminal premise "+n);
sameText(defBody(B.globalSource,"SeventeenTenProfiles"),inst(ten.returnType),"entire full18 return specialized without dropping a field");
eq(conjunctions(defBody(B.globalSource,"SeventeenTenProfiles")).length,8,"all eight full18 result fields retained");
sameText(haveType(B.globalSource,"hTen"),"SeventeenTenProfiles u L","full18 result on same U word");
has(B.globalSource,"hGrowG hPrefixG hGuard","full18 growing clock/prefix/actual guard all supplied");
ck(!/\b(?:admissible_congr|funext|Classical\.choose)\b/.test(B.globalSource),"no unbounded source-word equality or witness choice introduced");
eq((B.globalSource.match(/growing_seventeen_fourth_profiles u/g)||[]).length,1,"full18 applied exactly once");
eq((B.globalSource.match(/global_not_nine_fifteen_seventeen_correlations t/g)||[]).length,1,"whole parent applied exactly once");

function identity(left,right,vars,label){const a=affine(left,vars),b=affine(right,vars);ck(same(a,b),label,{left,right});scalarRecords.push({kind:"unbounded_affine_identity",label,left,right,variables:vars});}
function gezero(expr,vars,label){const a=affine(expr,vars);ck(Object.values(a).every(v=>v>=0),label,{expr,coefficients:a});scalarRecords.push({kind:"nonnegative_Nat_affine_expression",label,expr,variables:vars});}
identity("16 + 1","17",[],"first reflected branch selects actual R reflected bit one");
ck(18!==17,"second reflected branch is impossible from exact Q3");
ck(16!==15,"U2sixteen branch is impossible from same U2fifteen");
identity("29 + n","4 + (25 + n)",["n"],"Lminus4 exact nonnegative witness");
identity("29 + n","5 + (24 + n)",["n"],"Lminus5 exact nonnegative witness");
identity("29 + n","3 + (26 + n)",["n"],"Lminus3 exact nonnegative witness");
identity("30 + n","5 + (25 + n)",["n"],"ellminus5 exact nonnegative witness");
identity("30 + n","1 + 4 + (25 + n)",["n"],"ellminus1minus4 same reflected witness");
gezero("24 + n",["n"],"all local reflected indices nonnegative");
gezero("25 + n",["n"],"4 strictly below L29+n");
gezero("26 + n",["n"],"4 strictly below ell30+n");
identity("30 + n","(25 + n) + 5",["n"],"ellminus5 at most ell without a stronger carry map");
identity("i + 1 + k","(i + 1) + k",["i","k"],"arbitrary i<ell parameterization ell=i+1+k");
gezero("i + 1",["i"],"reflected output k strictly below ell");
scalarRecords.push({kind:"Nat_subtraction_boundary",premise:"i < ell",substitution:"ell = i + 1 + k with k : Nat",derived:"ell - 1 - i = k < ell",finite_enumeration:false});
scalarRecords.push({kind:"inclusive_carry_boundary",maps:["hQMap : forall i<L","hEMap : forall i<ell","hNextMap : forall i<ell"],carry_conclusions:["i<=L","i<=ell","i<=ell"],used_indices:["L","ell","4","ell-5"],outside_original_tail_equality:false});
const namedFacts=[
 ["same history canonical row", "t-6 is retained; no subtraction guard is newly needed"],
 ["three nongrowth width collapse", "the three actual zero clocks reduce all iterPairs widths to L"],
 ["growing map at terminal boundary", "carry_congr_upto covers i=L from input equality only below L"],
 ["global extended output map", "extended_congr_upto covers every i and the reflected output argument"],
 ["actual E width", "entry.incoming_width with W=L gives ell=L+1"],
 ["ordinary E and successor carry bounds", "all guard inputs are in the <=ell conclusion range"]
];
for(const [label,evidence]of namedFacts)scalarRecords.push({kind:"source_api_obligation",label,evidence});
findings.push(
 "The public domain remains exactly the original eight callers, with no new selected-r, room, map or guard premise.",
 "All seven preceding same-history result fields and the ExistingHeadRefinement are retained literally.",
 "The new result uses the exact q supplied by the old correlation branch, preserving q.d=p, q.L=L and q.r=columnSum p L 4.",
 "The exact old Original24 correlated history and SevenEightCorrelation remain paired with that q; no table row or realization is selected.",
 "Canonical admissibility and the two admissible_next applications supply the same U/T/R words at the same L under the retained nongrowth clocks.",
 "The seven-fold continuation projection, thirteenth future field and Q3seventeen case split derive current lower100/reflected011.",
 "The U2fifteen arm of the retained ThreeZeroPrefix supplies Q2seven without replaying its classifier.",
 "The exact three iterPairs steps give W=L and a bounded same-column G map; the real terminal growth clock is transported at inclusive index L.",
 "The extended congruence theorem makes the growing successor equal at every output index without assuming equality of arbitrary original-word tails.",
 "The actual incoming record gives ell=L+1 and a bounded actual E map; no new actual canonical row is chosen.",
 "The same profiled run gives E nongrowth and the current E/Q DoubleLowGuard at index four.",
 "The nongrowing successor map is derived only for i<ell; its reflected index ell-1-i is proved in range.",
 "Carry congruence transports both ordinary and reflected guard carries at four and ell-5. The final width rewrite is exactly ell=L+1.",
 "All eighteen full18 operands and the complete eight-field result match the reviewed supplier, including the growing equation and ten correlated rows.",
 "The imported audit applies all eight callers and asks the fully qualified axiom query; source and audit remain unchanged.",
 "Support388's full18/local17 authorship and Root's original route proposal are disclosed. Only this new adapter is independently reviewed; closed parent479 and Root full18 peer74 are reused without replay.",
 "All new width and case consequences are universal symbolic identities; no finite ancestry/classifier/native computation was executed.",
 "This is a conditional necessary-profile source review, not compilation, native admission, realizability, an unconditional r6 seed, or global closure."
);
return U.json({
 schema:"support388-original8-seventeen-tenprofiles-independent-report-v1",
 status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
 reviewer:input.reviewer,author:input.author,
 selected:{source:input.pins.globalSource,audit:input.pins.globalAudit},
 counts:{checks:checks.length,findings:findings.length,public_endpoints:1,public_arities:[8],source_applications:14,audit_applications:1,explicit_operands:88,literal_carries_receiver_operands:1,full18_arguments:18,retained_parent_fields:7,returned_same_history_fields:8,symbolic_obligations:scalarRecords.length},
 findings,checks,applications:callRecords,symbolic_obligations:scalarRecords,
 exact_reuse:{parent479:"019804308f7f6a50de5ac6152960bac42f3bdac4",full18_peer74:"be7624001ba8002fd474484bf01774cff7705a1e",full18_resolution:"0bf4c1da40cbac58237a29bde5830a56c726ac91",local17_peer219:"953f6f9ca036e0134644e516b1eed69a9371d500"},
 scope:input.scope,source_corrections:0,audit_corrections:0,
 native_execution:null,native_object:null,native_admission:null,activation:null,cost:null
});
