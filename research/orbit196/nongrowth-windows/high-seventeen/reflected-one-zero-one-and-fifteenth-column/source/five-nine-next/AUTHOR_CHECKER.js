function check(I){
const B=I.build_input,O=I.outputs,H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,compact,spine};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),C=[],F=[];
function add(id,ok,evidence){C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
const eq=(a,b)=>P.compact(a)===P.compact(b);
for(const[k,v]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,parent_metadata:B.parent.metadata,foundation:B.foundation,...O})){
 const p=pin(v.raw);for(const key of["git_blob","bytes","sha256"])add(k+"-"+key,p[key]===v.pin[key],p[key]);
}
for(const k of Object.keys(O))add(k+"-genuine-whole-read",I.output_custody[k].genuine_create===true&&I.output_custody[k].full_readback===true,I.output_custody[k]);
add("builder-whole-pin",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("build-input-whole-pin",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("complete-build-input",JSON.stringify(JSON.parse(I.build_input_raw))===JSON.stringify(B),"Complete input is embedded.");
add("build-saved-before-execution",I.build_receipt.saved_before_execution===true&&I.build_receipt.runs===2&&I.build_receipt.whole_equal===true,I.build_receipt);
const d=JSON.parse(O.delta.raw),m=JSON.parse(O.metadata.raw),pm=JSON.parse(B.parent.metadata.raw),s=O.source.raw,a=O.audit.raw,e=B.endpoint;
add("whole-source-inverse",s.replace(d.source_addition,"")===B.parent.source.raw,"The one inserted public declaration and axiom print retract exactly.");
add("whole-audit-prefix",a===B.parent.audit.raw+d.audit_addition,"Every previous imported audit byte remains.");
add("old-endpoint-metadata",JSON.stringify(m.endpoints.slice(0,2))===JSON.stringify(pm.endpoints),"Both old contracts remain literal.");
for(const n of pm.endpoints.map(x=>x.name)){
 const x=P.decl(s,"theorem "+n),y=P.decl(B.parent.source.raw,"theorem "+n);
 add(n+"-old-domain",x.domain===y.domain,x.names);
 add(n+"-old-result",x.result===y.result,x.result);
 add(n+"-old-proof",x.body===y.body,"Whole old proof unchanged.");
}
const x=P.decl(s,"theorem "+e.name);
add("new-full20-arity",x.names.length===20,x.names);
add("new-full20-domain",x.domain===e.domain,x.domain);
add("new-complete-result",x.result===e.result,x.result);
add("new-proof-exact",x.body.trim()===e.proof.trim(),"Literal saved proof.");
const expectedAudit="\nexample : ∀ "+e.domain+",\n    "+e.result+" := by\n  exact "+B.module+"."+e.name+"\n\n#print axioms "+B.module+"."+e.name+"\n";
add("new-full20-imported-audit",d.audit_addition===expectedAudit,expectedAudit);
add("all-three-axiom-prints",(s.match(/^#print axioms /gm)||[]).length===3&& (a.match(/^#print axioms /gm)||[]).length===3,"Three exact endpoint prints in each file.");
add("Foundation-only",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),"No new dependency.");
for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 add("option-"+opt,s.includes("set_option "+opt),"Inherited unchanged settings.");
add("no-admissions",! /\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s),"No admission or unsupported bare tactic.");
for(const name of["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","back_column_equation","output_bounded"])
 add("Foundation-public-"+name,new RegExp("(?:theorem|def)\\s+"+name+"\\b").test(B.foundation.raw),B.foundation.pin.git_blob);
const prefix=s.slice(0,s.indexOf("theorem three_growing_five_nine_large_next"));
add("all-old-helper-bodies-literal",prefix===B.parent.source.raw.slice(0,B.parent.source.raw.indexOf("theorem three_growing_five_nine_large_next")),"No helper reproof or new visibility.");
for(const term of["f","a","e"]){
 add("normalization-"+term+"-next",x.body.includes("carry "+term+" (i+2)"),"Explicit normalized i+2 atoms.");
 add("bounds-"+term,x.body.includes("column_constraints "+term+" "), "Actual row bounds before omega.");
 add("growth-"+term,x.body.includes("growing_balance "+term+" "), "Actual growing equation.");
}
add("known-F-current-four",e.domain.includes("f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0"),"Exact original ports.");
add("known-A-E-current",e.domain.includes("a i=7 ∧ e i=16")&&e.domain.includes("backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"),"Exact middle ports.");
add("known-next-lows",e.domain.includes("carry a (i+1)=0 ∧ carry e (i+1)=1"),"All three incoming low bits001.");
add("known-F-next-eighteen",e.domain.includes("f (i+1)=18"),"No hidden tail or guard.");
add("strict-interior-room",e.domain.includes("(hRoom : i+1<L)"),"All three input rows have at least this interior point.");
const rows=[];
for(let fb=0;fb<=1;fb++)for(let ab=0;ab<=1;ab++)for(let eb=0;eb<=1;eb++){
 const fl=Math.floor(18/10),fr=Math.floor((18+fb)/10),A=18+4+fr-10*fl;
 const al=Math.floor(A/10),ar=Math.floor((A+ab)/10),E=A+7+ar-10*al;
 const el=Math.floor((E+1)/10),er=Math.floor((E+eb)/10),D=E+16+1+er-10*(el+1);
 const row={free_after_reflected:[fb,ab,eb],coefficients:[18,A,E,D],low_after:[fl,al,el],reflected_current:[fr,ar,er]};
 rows.push(row);
 add("derived-row-"+fb+ab+eb+"-coefficients",A===13&&E===11&&D===9,row);
 add("derived-row-"+fb+ab+eb+"-low",fl===1&&al===1&&el===1,row.low_after);
 add("derived-row-"+fb+ab+eb+"-reflected",fr===1&&ar===1&&er===1,row.reflected_current);
 add("derived-row-"+fb+ab+eb+"-bounds",[A,E,D].every(v=>v>=0&&v<=18),"Bounded analytic illustration only.");
}
add("parent-peer-qualified",B.parent.independent.checks===594&&B.parent.independent.reproduction==="5cf2ef5e98a09c5294490d358f4869b755d35a04","Exact parent peer is reused, not replayed.");
F.push(
"Whole prior full20/full18 source and imported audits retract byte-exactly.",
"One new public20 keeps all actual growing maps, room, admissibility and carry ports explicit.",
"The new conclusion is A-next13, E-next11, D-next9 with all six named carries1.",
"Three bounded column equations determine this without a future guard or arbitrary-tail hypothesis.",
"The eight substitutions preserve all free reflected-after bits; they are illustrations, not a word/classifier census.",
"All primitive helper bodies remain literal from the already reviewed parent.",
"The parent independent594+16 is reused; this author report is a separate new-delta check.",
"The intended SAME-row actual join with guarded D-next7/8 is still separate.",
"No actual196 occurrence, global finite-width realization, or palindrome exclusion is claimed by this leaf alone.",
"No host, native compiler, original acquisition, ref mutation or old producer replay occurred.",
"Source remains uncompiled, with no independent peer claim for this new20.");
return {schema:"p196-four-eighteen-next-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:F.length,check_results:C,finding_results:F,derived_substitutions:rows,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),native:0};
}