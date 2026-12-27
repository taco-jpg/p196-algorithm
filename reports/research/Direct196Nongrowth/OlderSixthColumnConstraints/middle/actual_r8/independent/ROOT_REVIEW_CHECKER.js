function compact(s){return s.replace(/\s/g,"");}
function declaration(s,mark){let p=s.indexOf(mark);if(p<0)throw Error("missing "+mark);p+=mark.length;const groups=[];while(true){while(/\s/.test(s[p]||""))p++;if(s[p]!=="(")break;const a=p;let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);groups.push(s.slice(a,p));}while(/\s/.test(s[p]||""))p++;if(s[p]!==":")throw Error("colon");const end=s.indexOf(":=",p);return{groups,args:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)),result:s.slice(p+1,end).trim()};}
function firstConj(s){s=s.trim();if(s[0]!=="(")throw Error("outer");let d=0,p=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);return{first:s.slice(1,p-1).trim(),tail:s.slice(p).trim()};}
function privatePart(s,name){const a=s.indexOf("private theorem "+name);if(a<0)throw Error(name);let end=s.length;for(const key of["\nprivate theorem ","\ntheorem "]){const p=s.indexOf(key,a+1);if(p>=0)end=Math.min(end,p);}return s.slice(a,end).trim();}
function between(s,a,b){const x=s.indexOf(a);if(x<0)throw Error(a);const y=s.indexOf(b,x+a.length);if(y<0)throw Error(b);return s.slice(x,y).trim();}
function argumentsOf(s){const xs=[];let d=0,word="";for(const c of s.trim()){if(/\s/.test(c)&&d===0){if(word){xs.push(word);word="";}continue;}word+=c;if(c==="(")d++;if(c===")")d--;}if(word)xs.push(word);return xs;}
function reviewMiddleActual(I){
const H=new Function(I.hash_source)(),p=JSON.parse(I.packet_raw),fs=Array.isArray(p.files)?p.files:Object.entries(p.files).map(([path,f])=>({path,...f})),checks=[];
function check(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
const file=path=>{const f=fs.find(f=>f.path===path);if(!f)throw Error(path);return f.content;};
check("packet_identity",H.textPin(I.packet_raw).git_blob==="b455e2b4cb2fb8a8416923ec79736cb05c3244ea");
for(const f of fs){const pin=H.textPin(f.content);check("member:"+f.path,pin.git_blob===f.git_blob&&pin.bytes===f.bytes&&pin.sha256===f.sha256,pin);}
const src=file("ActualElevenOlderMiddleEight.lean.txt"),audit=file("ImportedAudit.lean.txt"),old=file("original/OlderForks.lean.txt"),oldAudit=file("original/OlderForksFullAudit.lean.txt"),guarded=file("original/Guarded24.lean.txt");
const a=declaration(src,"theorem actual196_older_middle_forces_eight"),b=declaration(audit,"example"),c=declaration(old,"theorem actual196_older_incoming_forks"),d=declaration(oldAudit,"example");
check("four_full24_counts",[a,b,c,d].every(x=>x.args.length===24),[a.args,b.args,c.args,d.args]);
check("source_original_binders",JSON.stringify(a.groups)===JSON.stringify(c.groups));
check("audit_original_binders",JSON.stringify(b.groups)===JSON.stringify(d.groups));
check("source_audit_binders",JSON.stringify(a.groups)===JSON.stringify(b.groups));
const x=firstConj(a.result),y=firstConj(b.result);
check("complete_source_parent_inverse",x.first===c.result);
check("complete_audit_parent_inverse",y.first===d.result);
check("exact_new_conclusion",compact(x.tail)==="∧(wordPrefix(columnSumcC)5=[4,14,2,16,6]→r=8)");
check("new_audit_conclusion_same",compact(x.tail)===compact(y.tail));
for(const name of["canonical_next_columns","retained_fork_fourth","low_carries_from_prefixes"])check("unchanged_helper:"+name,privatePart(src,name)===privatePart(guarded,name));
check("unchanged_backward_join",between(src,"    have hJP :","    have hEighteen :")===between(guarded,"    have hJP :","    have hEighteen :"));
check("no_forbidden_proofs",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(src+"\n"+audit)));
const expectedImports=["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks","P196.Direct196Nongrowth.OlderBranchSixthEighteen","P196.Direct196Nongrowth.NongrowingSixThirteenPrefix","P196.Direct196Nongrowth.MiddleEighteenForwardClosure"];
check("exact_literal_imports",JSON.stringify([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(expectedImports));
const close=argumentsOf(between(src,"MiddleEighteenForwardClosure.middle_eighteen_forces_fifteen","    have hFNext4").slice("MiddleEighteenForwardClosure.middle_eighteen_forces_fifteen".length));
check("closure_full18_application",close.length===18,close);
const expectedClose=["(columnSum c C)","(columnSum b B)","(columnSum f U)","C","(NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)","hBAdmissible","hFAdmissible","hC6","hcNG","hBTerminal","hFTerminal","hNextCB","hNextBF","hC4","hEighteen","hB4","hF3","hF4"];
check("closure_same_row_roles",close.map(compact).join("|")===expectedClose.map(compact).join("|"));
const forward=argumentsOf(between(src,"NongrowingSixThirteenPrefix.nongrowing_six_with_eighteen_forces_fourteen","    have hB4").slice("NongrowingSixThirteenPrefix.nongrowing_six_with_eighteen_forces_fourteen".length));
check("companion_full8_application",forward.length===8&&compact(forward[0])==="(columnSumcC)"&&forward[7]==="hEighteen",forward);

const body=compact(src);
for(const [label,term]of[
["time_bound","haveht19:19≤t:=byomega"],
["width_U_C","havehUC:U=C:=byomega"],
["actual_A_prefix","havehAP:wordPrefix(columnSumaV)5=[9,16,11,9,r+7]:=hParent.1.1.1.2.1"],
["F_growth","havehfG:carry(columnSumfU)U=1:=hParent.1.1.1.2.2.2.2.1"],
["F_third","havehF3:columnSumfU3=5:=hParent.1.2.2.2.1"],
["same_H_eighteen","havehEighteen:columnSumcC5=18:=by"],
["same_B_fourteen","havehB4:columnSumbB4=14:=(hCB4(byomega)).symm.transhNextFourteen"],
["same_A_fifteen","havehA4:columnSumaV4=15:=(hFA4(byomega)).symm.transhFNext4"],
["same_A_parameter","changecolumnSumaV4=r+7athAP4"]])check(label,body.includes(term));
const edges=[
["M_to_K","canonical_next_columns(orbit196(t-8))hgHGhhhgStep"],
["K_to_J","canonical_next_columns(orbit196(t-7))gjGJhghjStep"],
["J_to_H","canonical_next_columns(orbit196(t-6))jcJChjhcStep"],
["H_to_G","canonical_next_columns(orbit196(t-5))cbCBhchbStep"],
["G_to_F","canonical_next_columns(orbit196(t-4))bfBUhbhfStep"],
["F_to_A","canonical_next_columns(orbit196(t-3))faUVhfhaStep"]];
for(const[n,t]of edges)check("canonical_edge:"+n,body.includes(t));
const table=file("context/TwoRank.lean.txt");
function readTable(name){const line=table.split("\n").find(l=>l.startsWith("def "+name+" :"));if(!line)throw Error(name);return JSON.parse(line.slice(line.indexOf(":=")+2).replace(/\(/g,"[").replace(/\)/g,"]"));}
const triples=readTable("retainedTriples"),quads=readTable("retainedQuadruples");
check("table_F4_after_G14",triples.length===9&&triples.filter(q=>q[1][4]===14).every(q=>q[0][4]===9));
const mid=quads.filter(q=>JSON.stringify(q[3])==="[4,14,2,16,6]").map(q=>({r:q[0][4]-7,A4:q[0][4],F4:q[1][4],G4:q[2][4]}));
check("retained_middle_scope",JSON.stringify(mid.map(q=>q.r))==="[5,6,7,8]");
check("middle_r8_only_after_A15",mid.filter(q=>q.A4===15).length===1&&mid.find(q=>q.A4===15).r===8);
check("no_new_actual_premise",p.new_public_hypotheses===0||p.new_public_hypotheses===false||JSON.stringify(p.new_public_hypotheses)==="[]",p.new_public_hypotheses);
return {schema:"p196-root-middle-eight-independent-source-review-v1",status:"PASS_FOCUSED_SOURCE_API_SCOPE_NATIVE_PENDING",source_packet:H.textPin(I.packet_raw),source:H.textPin(src),audit:H.textPin(audit),checks,passed:checks.length,failed:0,full_arguments:24,retained_middle_quadruples:mid,independent_scope_findings:[
"Entire original24 binder sequence 和 accepted OlderForks source/audit return types are byte-exact first conjuncts.",
"Three pre-existing helpers 和 the backward SAME-row join block are byte-identical to the independently reviewed guarded24 source.",
"Root manually inspected the complete new proof: both new canonical future edges preserve C/B/U/A identity; width conversions follow U=B=C 和 V=U+1.",
"The independent full18 supplier proves nextF4=15; the actual F→A equality 和 A4=r+7 give r=8.",
"The accepted table leaves a genuine r8 middle-prefix arm. No full P196 exclusion or actual occurrence is claimed.",
"This focused review reuses earlier supplier source reviews. It is not Lean compilation, official kernel replay, or a new imported-axiom result."
],native:0,provider_originals:0,host:0};
}
