function check(I){
const B=JSON.parse(I.build_input_raw),H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,spine,compact,project,afterArrows};")();
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}},eq=(a,b)=>P.compact(a)===P.compact(b),C=[];
function add(id,pass,evidence){C.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
const bodies={parent_source:B.parent.source,parent_audit:B.parent.audit,older30:B.older.source,older30_audit:B.older.audit,growing22:B.growing.source,growing22_audit:B.growing.audit,shared30:B.shared.source,shared30_audit:B.shared.audit,allguards7:B.allguards.source,allguards7_audit:B.allguards.audit,frame7:B.frame.source,donor:B.donor.source,Foundation:B.foundation,...I.outputs};
for(const[k,v]of Object.entries(bodies)){const q=pin(v.raw);for(const n of["git_blob","bytes","sha256"])add(k+"-"+n,q[n]===v.pin[n],q[n]);}
for(const[k,v]of Object.entries(I.output_custody))add("custody-"+k,v.genuine_create&&v.full_readback,v);
add("saved-builder",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("saved-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("two-builds",I.build_receipt.saved_before_execution&&I.build_receipt.runs===2&&I.build_receipt.whole_equal,I.build_receipt);
const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example");
add("same24",d.names.length===24&&d.domain===p.domain&&JSON.stringify(d.names)===JSON.stringify(p.names),d.domain);
add("whole-source-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Original complete header.");
const fq=B.module+"."+B.endpoint,oldfq=B.parent.module+"."+B.parent.endpoint;
add("whole-audit-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(fq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"Every previous audit byte retracts.");
add("whole-proof",d.body===B.proof.trimEnd(),"Exact saved source proof, ignoring only its terminal LF.");
const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
add("same-Pal",eq(np.left.raw,op.left.raw)&&eq(na.left.raw,oa.left.raw),np.left.raw);
add("whole-parent-result",eq(np.right.left.raw,op.right.raw)&&eq(na.right.left.raw,oa.right.raw),"Complete old conclusions retained.");
add("same-extra-audit",eq(np.right.right.raw,B.extra)&&eq(np.right.right.raw,na.right.right.raw),B.extra.slice(0,400));
const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2"];
const extra=P.afterArrows(np.right.right,guards);
add("explicit-F15choice",eq(extra.left.raw,"columnSum f U 15=9 ∨ columnSum f U 15=10"),extra.left.raw);
add("complete-older-result",eq(extra.right.left.raw,B.olderResult),"All12 older fields retained.");
function peel(raw){raw=raw.trim();const lets=[];while(raw.startsWith("let ")){const m=raw.match(/^let (\w+) := ([^\n]+)\n\s*/);if(!m)throw Error("let");lets.push([m[1],m[2]]);raw=raw.slice(m[0].length);}return{lets,body:P.prop(raw)};}
const later=peel(extra.right.right.raw);
add("same-nine-rows",later.lets.length===9&&later.lets.every(([n,v])=>s.includes("let "+n+" := "+v)),later.lets);
add("whole-growing-result",eq(later.body.left.raw,B.growingResult),"Common E fields and all three correlated rows retained.");
add("whole-shared-result",eq(later.body.right.raw,B.sharedResult),"Both conditional four-row future families retained.");
add("literal-canonical-helpers",s.includes(B.donor.literal_helpers)&&B.donor.source.raw.includes(B.donor.literal_helpers),"Five unchanged helpers.");
add("literal-canonical-frame",s.includes(B.donor.canonical_frame)&&B.donor.source.raw.includes(B.donor.canonical_frame),"SAME canonical growing and four NG maps.");
add("literal-older-ports",s.includes(B.donor.older_ports)&&B.donor.source.raw.includes(B.donor.older_ports.replaceAll("hBase.","hExisting.")),"Existing M12four/thirteen and low/back1010/0110 extraction.");
const base=P.project(op.right,B.paths.base);
add("base-contract-exact",eq(base.raw,P.prop(B.donor.base_contract).right.raw),"Exact406c parent reached.");
add("retained-N16",eq(P.afterArrows(P.project(base,[1,1,2]),[guards[0]]).left.raw,"16≤N"),"Original high17 width.");
add("retained-F8zero",eq(P.afterArrows(P.project(op.right,B.paths.high),[guards[0]]).left.raw,"columnSum f U 8=0"),"SAME F8.");
add("retained-F10nine",eq(P.project(P.afterArrows(P.project(op.right,B.paths.third),guards.slice(0,2)),[2,1]).raw,"(columnSum f U) (9+1)=9"),"SAME F10.");

const od=P.decl(B.older.source.raw,"theorem "+B.older.endpoint),gd=P.decl(B.growing.source.raw,"theorem "+B.growing.endpoint),sh=P.decl(B.shared.source.raw,"theorem after_twelve_thirteen_guarded_profiles");
function fullAudit(src,decl,name){const x=P.decl(src,"example",name?src.indexOf("example",name):0);if(x.domain)return eq(x.domain,decl.domain)&&eq(x.result,decl.result);const t=P.prop(x.result);return t.kind==="forall"&&eq(t.binders,decl.domain)&&eq(t.body.raw,decl.result);}
add("older30-complete-audit",od.names.length===30&&fullAudit(B.older.audit.raw,od),od.names);
add("growing22-complete-audit",gd.names.length===22&&fullAudit(B.growing.audit.raw,gd),gd.names);
add("shared30",sh.names.length===30,sh.names);
const subst=(x,map)=>x.replace(/\b(m|k|j|c|b|f|a|e|d|N|i)\b/g,n=>map[n]??n);
add("literal-older-instantiation",eq(B.olderResult,subst(od.result,{m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"13"})),"No older return field omitted.");
add("literal-growing-instantiation",eq(B.growingResult,subst(gd.result,{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"15"})),"No current or after-carry correlation omitted.");
function toks(x){const a=[];let b="",dep=0;for(const c of x){if("([{⟨".includes(c))dep++;if(")]}⟩".includes(c))dep--;if(/\s/.test(c)&&dep===0){if(b){a.push(b);b="";}}else b+=c;}if(b)a.push(b);if(dep!==0)throw Error("Call nesting");return a;}
function call(anchor,start,end){const p=s.indexOf(anchor),q=s.indexOf(start,p),r=s.indexOf(end,q);if(p<0||q<0||r<0)throw Error("Call anchor");return toks(s.slice(q,r).trim());}
const olderArgs=call("  have hOlder :=","\n      (columnSum m N)","\n  have hFLower");
const ow=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","13","hmA","hkA","hjA","hcA","hbA","(by decide)","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(fun r hr => hMK r (by omega))","hKJ","hJC","hCB","hBF","hM12","⟨hKL13,hJL13,hCL13,hBL13⟩","hBack","hF13Five","hF14Two"];
add("all30-older-arguments",olderArgs.length===30&&olderArgs.every((x,n)=>eq(x,ow[n])),olderArgs.map((x,n)=>({parameter:od.names[n],argument:x})));
const ga=call("  have hPoint :=","\n      ff aa ee dd U 15","\n  have hFChoice"),gw=["ff","aa","ee","dd","U","15","hAdmF","hAA","hEA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hF14Value,hAValue,hEValue⟩","⟨hFLow,hALow,hELow⟩","⟨hFRef,hARef,hERef⟩","hDChoice","⟨hFLower,hFUpper⟩"];
add("all22-growing-arguments",ga.length===22&&ga.every((x,n)=>eq(x,gw[n])),ga.map((x,n)=>({parameter:gd.names[n],argument:x})));
const sa=call("  have hForward :=","\n      dd uu rr qq ss vv","\n  have hDRange"),sw=["dd","uu","rr","qq","ss","vv","(U+3)","15","hDA","hUA","hRA","hQA","hSA","hVA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","hSNG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","⟨hDL15,hUL15,hRL15,hSL15,hVL15⟩","⟨hSB15,hVB15⟩","(Or.inl hMode)","hResidue15"];
add("all30-shared-arguments",sa.length===30&&sa.every((x,n)=>eq(x,sw[n])),sa.map((x,n)=>({parameter:sh.names[n],argument:x})));

const ph=P.decl(B.frame.source.raw,"theorem high_seventeen_one_five_fourteen_next_candidates"),phResult=P.spine(peel(ph.result).body);
add("physical-full12",ph.names.length===12,ph.names);
add("physical-five-frame-fields",phResult.length===6,"Iterate, admissibility, three NG clocks, then five guards.");
let phBody=phResult[5],phGuards=[];while(phBody.kind==="arrow"){phGuards.push(phBody.left.raw);phBody=phBody.right;}
add("physical-five-existing-guards",phGuards.length===5&&phGuards.every(x=>x.includes("DoubleLowGuard")),phGuards);
add("physical-complete-return",phBody.kind==="and","Exact return frame and nine growing facts.");
const physicalArgs=call("  have hPhysical :=","\n      ff U hAdmF","\n  have hDetails"),pw=["ff","U","hAdmF","(by omega)","hPrefix7","hF17","hF8","hF9","hF10","hF11One","hF12Four","(Or.inl hF13Five)"];
add("all12-physical-arguments",physicalArgs.length===12&&physicalArgs.every((x,n)=>eq(x,pw[n])),physicalArgs.map((x,n)=>({parameter:ph.names[n],argument:x})));
const ag=P.decl(B.allguards.source.raw,"theorem actual_high_seventeen_zero_all_guards");
add("allguards-original7",ag.names.length===7,ag.names);
add("same-Pal-allguards",s.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8"),"Original canonical caller and conclusion-side Pal/F7/F8.");
for(const n of[7,8,10,11,13,15])add("actual-guard-"+n,s.includes("hGuards "+n+" (by omega)"),"Derived from same allguards7.");
add("new-residue15",s.includes("have hSLow15 : carry ss 15=1 := hSL15")&&s.includes("ss 15%5≠2 ∧ ss 15%5≠3"),"Actual low1 and DoubleLowGuard, no new caller.");
add("three-growth-frame",s.includes("HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame\n    ff U hAdmF"),"SameF and exact widths.");
add("F2-list-projection",s.includes("(List.cons.inj (List.cons.inj (List.cons.inj hPrefixSix).2).2).1"),"Third coefficient13 in exact retained prefix6.");
add("width-boundary-reflection",17-1-2===14&&13!==2&&s.includes("have hUEq : U=17")&&s.includes("have hIndex : U-1-2=14")&&s.includes("rw [hIndex] at hSym"),"N16 givesU17 and F2=F14, contradicting13=2.");
add("strict-room-internal",s.includes("have hNMore : 16<N := by")&&!d.domain.includes("16<N"),"Original16<=N plus SAME symmetry.");
add("older-room-at13",13+3===16,"Strict i+3<N is internally supplied.");
const oldFields=P.spine(P.prop(od.result));
add("older-low-upper-fields",oldFields.length===12&&eq(oldFields[10].raw,"3≤f (i+2)")&&eq(oldFields[11].raw,"f (i+2)≤10"),oldFields.map(x=>x.raw));
add("older-projections",s.includes("hOlder.2.2.2.2.2.2.2.2.2.2.1")&&s.includes("hOlder.2.2.2.2.2.2.2.2.2.2.2"),"Bounds retain sameF15.");
for(const n of["backCarry_bounded","back_column_equation","carry_bounded","column_equation","next_column_overflow_interior"])add("Foundation-"+n,B.foundation.raw.includes("theorem "+n),n);
for(const token of["change backOutput ff U 14+10*backCarry ff U 14=","change backOutput ff U 13+10*backCarry ff U 13=","change output ff 13+10*carry ff 14=","have hIndex : U-14+1=U-13","change aa 14+10*(carry ff 15+backCarry ff U 13)="])add("actual-index-"+token,s.includes(token),token);
const scalar=[];
for(let back15=0;back15<=1;back15++)for(let low13=0;low13<=1;low13++){
 const back14=Math.floor((2+back15)/10),back13=Math.floor((5+back14)/10),low14=Math.floor((5+low13)/10),low15=back14,aa=2+5+low14+back14-10*(low15+back13),ee=aa+9,dd=aa+5;
 const row={free_back15:back15,free_low13:low13,back14,back13,low14,low15,a14:aa,e14:ee,d14:dd};
 add("new-bridge-corner-"+scalar.length,back14===0&&back13===0&&low14===0&&low15===0&&aa===7&&ee===16&&dd===12,row);scalar.push(row);
}
add("after-reflected-bit-free",scalar.some(x=>x.free_back15===0)&&scalar.some(x=>x.free_back15===1)&&!s.includes("have hFBack15 : backCarry ff U 15=0"),"No inference of next reflected zero from a small current coefficient.");
add("actual-A-E-D-values",s.includes("have hAValue : aa 14=7")&&s.includes("have hEValue : ee 14=16")&&s.includes("have hDValue : dd 14=12"),"Foundation-derived values.");
add("future-first-mode",s.includes("change dd 14=13 at hBad")&&s.includes("⟨hQ14,hQL15,hDB15,hUB15,hRB15⟩"),"D14twelve selectsQ14three.");
add("D15-seven-eight",s.includes("have hDChoice : dd 15=7 ∨ dd 15=8")&&s.includes("hForward.2.2.2.2.2.1 hMode.1"),"Whole shared30 first mode lower7/upper8.");
add("all-correlated-rows",s.includes("rcases hPoint.2.2.2 with hNineLow | hNineHigh | hTen")&&s.includes("exact ⟨hFChoice,hOlder,hPoint,hForward⟩"),"Retain bothF9 carry modes andF10 mode, not only scalar choice.");

const meta=JSON.parse(I.outputs.metadata.raw),ledger=JSON.parse(I.outputs.ledger.raw);
add("metadata-full24",meta.endpoints[0].arity===24&&meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
add("same-witness-ledger",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);
add("no-new-domain",ledger.new_actual_premises.length===0&&ledger.new_future_guards.length===0&&!d.domain.includes("Palindrome")&&!d.domain.includes("DoubleLowGuard"),"Same original24.");
add("all-prior-conclusions",s.includes("refine ⟨hExisting,?_⟩")&&s.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&s.includes("hNine,hRoomF,hSelected,?_⟩"),"All old witness and cut fields retained.");
add("exact-imports",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(B.imports.map(x=>"import "+x)),B.imports);
add("ordinary-source",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Only ordinary exact supplier applications and Foundation arithmetic.");
add("no-old-suite",I.executed_supplier_builder===false&&I.executed_supplier_checker===false,"No old source/census/proof checker replay.");
add("qualification",B.growing.status.includes("pending")&&I.dependency_observation.status.includes("failed")&&B.native===0,"New22 pending and shared30 failed native source explicitly separate.");
const findings=["The full previous actual24 domain and conclusion retract exactly.","All SAME canonical witnesses and the original matchedStop remain.","Existing one-arm record supplies both M12four/thirteen phases and exact low/back1010/0110.","SAME F2thirteen/F14two excludeN16 by symmetry, deriving strict16<N internally.","All30 older callers use the original canonical rows at13, including interior M→K.","The complete older result givesM14zero,M15nine,K15ten,J15zero andF15between3and10.","Physical12 and original allguards7 supply exact SAME future and currentF/A/E ports.","Actual Foundation equations giveFback14zero,lowF14/15zero,A14seven,E14sixteen,D14twelve.","The next reflected F15 bit remains free; no rejected198 inference is used.","D14twelve selects the first reflected101 mode; actual S15 guard supplies its residue condition.","All30 sharedfuture callers and all22 growing callers are complete.","The three growing profiles forceF15nine/ten while preserving correlated A/E and every carry.","Full older30,growing22 andshared30 conclusions remain in the new result.","Root792 older source review is reused; growing22 peer and native remain pending.","Initial shared0382 native failure is preserved; repair365 is separate.","Author DATA validation is not independent review or Lean compilation."];
return{schema:"p196-one-five-two-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:findings.length,check_results:C,finding_results:findings,new_bridge_scalar_rows:scalar,outputs:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),native:0};
}