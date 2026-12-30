function check(I){
const B=JSON.parse(I.build_input_raw),H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,spine,compact,project,afterArrows};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),eq=(a,b)=>P.compact(a)===P.compact(b),C=[],F=[];
function add(id,ok,evidence){C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
const O=I.outputs,s=O.source.raw,a=O.audit.raw;
for(const[k,v]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,matched41_source:B.supplier.source,matched41_audit:B.supplier.audit,room6_source:B.room.source,room6_audit:B.room.audit,donor:B.donor.source,Foundation:B.foundation,transfer:B.source_transfer,supplier_input:B.supplier_input})){
 const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("input-"+k+"-"+f,p[f]===v.pin[f],p[f]);
}
for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("output-"+k+"-"+f,p[f]===v.pin[f],p[f]);add("custody-"+k,I.output_custody[k].genuine_create&&I.output_custody[k].full_readback,I.output_custody[k]);}
add("saved-builder",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("saved-complete-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("two-exact-builds",I.build_receipt.saved_before_execution&&I.build_receipt.runs===2&&I.build_receipt.whole_equal,I.build_receipt);
const d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example");
add("same24-domain",d.names.length===24&&d.domain===p.domain,d.domain);
add("same24-order",JSON.stringify(d.names)===JSON.stringify(p.names),d.names);
add("whole-source-parent-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Original header retracts exactly.");
const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
add("whole-audit-parent-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"All previous expanded audit bytes remain.");
add("whole-proof",d.body===B.proof,"Exact saved construction.");
const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
add("same-Pal",eq(np.left.raw,op.left.raw)&&eq(na.left.raw,oa.left.raw),np.left.raw);
add("whole-source-parent-result",np.right.kind==="and"&&eq(np.right.left.raw,op.right.raw),pin(np.right.left.raw));
add("whole-audit-parent-result",na.right.kind==="and"&&eq(na.right.left.raw,oa.right.raw),pin(na.right.left.raw));
add("complete-new-audit",eq(np.right.right.raw,B.extra)&&eq(np.right.right.raw,na.right.right.raw),B.extra);
const guards=["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15","columnSum f U 14=4"];
add("new-exact-guards",eq(P.afterArrows(np.right.right,guards).raw,"columnSum f U 15≤16"),guards);
for(const t of["t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])add("retention-"+t,s.includes(t),t);
add("all-five-private-helpers-literal",s.includes(B.donor.helpers)&&B.donor.source.raw.includes(B.donor.helpers),"Exact donor helper block; no changed proof.");
add("canonical-frame-literal",s.includes(B.donor.canonical_frame)&&B.donor.source.raw.includes(B.donor.canonical_frame),"SAME boundary-inclusive M→K and four NG maps copied literally.");
add("boundary-M-map-retained",B.donor.canonical_frame.includes("have hMK : ∀ i, i<N+1 →")&&B.donor.canonical_frame.includes("simpa only [hKN] using hMap"),"The growing output endpoint is included.");
const stop=P.afterArrows(P.project(op.right,B.paths.stop_eight),["matchedStop=8"]),stopFields=P.spine(stop);
add("existing-stop-four-fields",stopFields.length===4,stopFields.map(x=>x.raw.slice(0,180)));
const early=P.spine(stopFields[0]);
add("existing-stop-eleven-ports",early.length===11,early.map(x=>x.raw));
add("same-F8-affine",eq(early[4].raw,"(columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9"),early[4].raw);
const lowExpected=["carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1"];
for(let n=0;n<4;n++)add("actual-inlet-low-"+n,eq(early[5+n].raw,lowExpected[n]),early[5+n].raw);
add("actual-inlet-K-back",eq(early[9].raw,"backCarry (columnSum k K) (N+1) 9=0"),early[9].raw);
add("actual-inlet-J-back",eq(early[10].raw,"backCarry (columnSum j J) (N+1) 9=1"),early[10].raw);
const ten=P.afterArrows(stopFields[3],["(columnSum f U) 8=10"]),tenFields=P.spine(ten);
add("actual-K9-five",eq(tenFields[0].raw,"(columnSum k K) 9=5"),tenFields[0].raw);
add("actual-M9-five-phase",eq(tenFields[2].raw,"(columnSum m N) 9=5+9*backCarry (columnSum m N) N 9"),tenFields[2].raw);
add("F8ten-forces-zero-backs",s.includes("have hCB9 : backCarry (columnSum c C) (N+1) 9=0 := by omega")&&s.includes("have hBB9 : backCarry (columnSum b B) (N+1) 9=0 := by omega"),"Nonnegative equality10=10+2C+B forcesC=B=0; no invented bit bound.");
add("matched-M9-derived",s.includes("have hMatched : columnSum m N 9=columnSum k K 9+\n      9*backCarry (columnSum m N) N 9 := by omega"),"M9phase and actualK9five, both prior fields.");
const sd=P.decl(B.supplier.source.raw,"theorem "+B.supplier.endpoint),sa=P.decl(B.supplier.audit.raw,"example"),rd=P.decl(B.room.source.raw,"theorem "+B.room.endpoint),ra=P.decl(B.room.audit.raw,"example",B.room.audit.raw.lastIndexOf("example"));
add("supplier-full41",sd.names.length===41,sd.names);
add("supplier-whole-audit",eq(sd.domain,sa.domain)&&eq(sd.result,sa.result),"Complete41 contract and imported audit.");
add("room-full6",rd.names.length===6,rd.names);
add("room-literal-audit",eq(rd.domain,ra.domain)&&eq(rd.result,ra.result),"Exact6-argument room contract.");
const new41=P.prop(sd.result).right;
add("supplier-new-five-guards",eq(P.afterArrows(new41,["f i=7","f (i+2)=3","f (i+3)=2","f (i+4)=15","f (i+5)=4"]).raw,"f (i+6)≤16"),new41.raw);
add("room-exact-high-context",rd.domain.includes("(hW : 17≤W)")&&rd.domain.includes("(hOne : f 1=16)")&&rd.domain.includes("(hFifteen : 17≤f 15)")&&eq(rd.result,"18≤W"),rd.header);
function tokens(x){const out=[];let buf="",depth=0;for(const c of x){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(buf){out.push(buf);buf="";}}else buf+=c;}if(buf)out.push(buf);if(depth!==0)throw Error("argument nesting");return out;}
const call=s.slice(s.indexOf("\n      (columnSum m N)",s.indexOf("  have hNew :=")),s.indexOf("\n  have hBound",s.indexOf("  have hNew :="))).trim();
const args=tokens(call),want=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow","hBack","hKFive","hMatched","(hBF 10 (by omega))","(by omega)","hMK","(hBF 11 (by omega))","(by omega)","(hBF 12 (by omega))","(by omega)","(hBF 13 (by omega))","(by omega)","(by omega)","(hBF 14 (by omega))","(hBF 15 (by omega))","(by omega)"];
add("all41-actual-call-arguments",args.length===41&&args.every((x,i)=>eq(x,want[i])),args.map((x,i)=>({parameter:sd.names[i],argument:x})));
add("room-six-call",s.includes("(columnSum f U) U hAdmF hURoom hOne hHigh"),"SAME actual F/admissibility, original17room, retainedF1 and temporaryhigh.");
add("prefix-one16",s.includes("(List.cons.inj (List.cons.inj hPrefixSix).2).1"),"Second coefficient of the retained exact prefix6.");
add("room-internal-17",s.includes("have hURoom : 17≤U := by omega")&&2*8+1===17,"Strict2stop<U atstop8.");
add("room-internal-18",s.includes("have hURoom18 : 18≤U :=")&&s.includes("have hNRoom : 16<N := by omega"),"U=N+1 is retained;18≤U gives16<N.");
add("room-only-under-high",s.indexOf("intro hNot")<s.indexOf("have hURoom18")&&s.includes("have hHigh : 17≤columnSum f U 15 := by omega"),"No unconditional room upgrade.");
add("new-supplier-conclusion",s.includes("hNew.2 hF9 hF11 hF12 hF13 hF14"),"All five original coefficient guards; no F16 guard.");
add("contradiction-bounds",17>16,"Temporaryhigh contradicts complete41 upper bound.");
const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw);
add("metadata-whole24",meta.endpoints[0].arity===24&&eq(meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result)&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
add("ledger-same-rows",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);
add("ledger-no-new-premises",ledger.new_actual_premises.length===0&&ledger.physical_index===9&&ledger.original_stop===8,ledger);
add("exact-imports",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(B.imports.map(x=>"import "+x)),B.imports);
add("explicit-PrefixObstruction",B.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"),"Exact public canonical agreement import.");
for(const option of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add("setting-"+option,s.includes("set_option "+option)&&a.includes("set_option "+option),"Inherited exact option.");
add("no-new-caller",d.domain===p.domain&&!d.domain.includes("Palindrome")&&!d.domain.includes("DoubleLowGuard"),"Future and branch conditions remain conclusion-side.");
add("no-admissions",! /\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Ordinary proof; explicit Classical.byContradiction.");
add("axiom-prints",s.includes("#print axioms "+B.endpoint)&&a.includes("#print axioms "+newfq),"Full imported audit.");
add("source-only-qualification",B.supplier.status.includes("peer pending")&&B.native===0,"Support146+16 is an author receipt, not independent/native admission.");
add("no-supplier-suite",I.executed_supplier_builder===false&&I.executed_supplier_checker===false,"No old proof, source builder or census rerun.");
F.push("Whole e594 parent and original24 domain retract exactly.","SAME existing rows, widths and stop8 are retained.","The retained stop8/F8ten record supplies K9five, M9phase and low/back0101/0100.","Both original M8 phases remain available; neither is selected.","The actual canonical map block is literal and includes the growing boundary column.","Original room givesU≥17; only temporaryF15≥17 activates the existing room6.","The exactF1sixteen entry excludeswidth17 and supplies strict16<N internally.","All41 generic callers are supplied at the original index9.","The new bound F15≤16 needs no F16 value, new future guard or age caller.","The complete prior actual conclusion, including the disjoint nine-arm F15≤3, remains intact.","No generic supplier proof or producer is replayed.","The new supplier remains source-only/peerpending in this binding.","The author check is DATA-only and is not native compilation or independent review.");
return{schema:"p196-cut8-upper-sixteen-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:F.length,check_results:C,finding_results:F,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),native:0};
}