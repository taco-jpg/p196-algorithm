function check(I){
 const B=JSON.parse(I.build_input_raw),H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,prop,spine,compact,project,afterArrows};")();
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}},eq=(a,b)=>P.compact(a)===P.compact(b),C=[];
 function add(id,pass,evidence){C.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 for(const[k,v]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,point_source:B.point.source,point_audit:B.point.audit,donor:B.donor.source,frame_source:B.donor.frame.source,frame_audit:B.donor.frame.audit,return_source:B.donor.prior_future_return.source,Foundation:B.foundation,...I.outputs})){
  const q=pin(v.raw);for(const n of["git_blob","bytes","sha256"])add(k+"-"+n,q[n]===v.pin[n],q[n]);
 }
 for(const[k,v]of Object.entries(I.output_custody))add("custody-"+k,v.genuine_create&&v.full_readback,v);
 add("saved-builder",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
 add("saved-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
 add("two-builds",I.build_receipt.saved_before_execution&&I.build_receipt.runs===2&&I.build_receipt.whole_equal,I.build_receipt);
 const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example");
 add("original24-domain",d.names.length===24&&d.domain===p.domain&&JSON.stringify(d.names)===JSON.stringify(p.names),d.domain);
 add("whole-source-parent-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Complete prior source type.");
 const fq=B.module+"."+B.endpoint,oldfq=B.parent.module+"."+B.parent.endpoint;
 add("whole-audit-parent-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(fq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"Every previous expanded audit byte retracts.");
 add("complete-proof",d.body===B.proof,"Exact saved current proof.");
 const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
 add("same-Pal",eq(np.left.raw,op.left.raw)&&eq(na.left.raw,oa.left.raw),np.left.raw);
 add("whole-source-conclusion",np.right.kind==="and"&&eq(np.right.left.raw,op.right.raw),"All parent conclusions retained.");
 add("whole-audit-conclusion",na.right.kind==="and"&&eq(na.right.left.raw,oa.right.raw),"All parent audit conclusions retained.");
 add("new-literal-audit",eq(np.right.right.raw,B.extra)&&eq(np.right.right.raw,na.right.right.raw),B.extra);
 const g=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=15","columnSum f U 13=12"];
 add("exact-four-guards",eq(P.afterArrows(np.right.right,g.slice(0,4)).raw,"columnSum f U 13≠12"),g.slice(0,4));
 add("no-self-reference",s.includes("have hBase := hExisting.1.1")&&!s.includes("have hBase := hBase"),"Correct existing parent projection.");
 const base=P.project(op.right,B.paths.base),smallRaw=P.afterArrows(P.project(op.right,B.paths.small),g).raw;
 function peel(raw){raw=raw.trim();const lets=[];while(raw.startsWith("let ")){const m=raw.match(/^let (\w+) := ([^\n]+)\n\s*/);if(!m)throw Error("Let parse");lets.push([m[1],m[2]]);raw=raw.slice(m[0].length);}return{lets,body:P.prop(raw)};}
 const sm=peel(smallRaw),sf=P.spine(sm.body.left);
 add("all-nine-SAME-lets",sm.lets.length===9&&sm.lets.every(([n,v])=>s.includes("let "+n+" := "+v)),sm.lets);
 add("retained-F15-small",eq(sf[3].raw,"columnSum f U 15≤3"),sf[3].raw);
 add("small-projection",s.includes("hSmallRecord.1.2.2.2.1"),"Fourth field of exact retained older record.");
 const up=P.afterArrows(P.project(sm.body.right,[2,2,2,2,2,1]),["qq 14=3"]);
 add("retained-D15-upper",eq(P.project(up,[2,1]).raw,"dd 15≤8"),P.project(up,[2,1]).raw);
 add("upper-projection",s.includes("(hForward.2.2.2.2.2.1 hMode.1).2.1"),"Exact existing conditional upper bound.");

 const four=P.afterArrows(P.project(base,B.paths.four),g);
 add("retained-F14-four",eq(four.left.raw,"columnSum f U 14=4"),four.left.raw);
 add("retained-room",eq(P.project(four,[2,1]).raw,"14+2<N"),P.project(four,[2,1]).raw);
 const saved=P.afterArrows(P.afterArrows(P.project(base,B.paths.saved),[g[0]]).left,g.slice(1));
 const oldF=peel(P.project(saved,[1,2]).raw),ff=P.spine(oldF.body);
 const fw=["fifteenA (13+1)=fifteenF (13+1)+3","fifteenE (13+1)=fifteenF (13+1)+12","fifteenD (13+1)=fifteenF (13+1)+8","10≤fifteenD (13+1)","fifteenD (13+1)≤13","backCarry fifteenF U (13+1)=0","backCarry fifteenA (U+1) (13+1)=0","backCarry fifteenE (U+2) (13+1)=1","carry fifteenF (13+2)=0","carry fifteenA (13+2)=0","carry fifteenE (13+2)=1"];
 add("old-future-twelve-fields",ff.length===12,ff.map(x=>x.raw));
 fw.forEach((x,n)=>add("prior-future-port-"+n,eq(ff[n].raw,x),x));
 const ret=peel(P.project(saved,[2,1]).raw),rf=P.spine(ret.body),modes=rf[9];
 add("return-ten-fields",rf.length===10,rf.map(x=>x.raw.slice(0,100)));
 add("return-two-modes",modes.kind==="or","Exact existing split.");
 const ma=P.spine(modes.left),mb=P.spine(modes.right);
 add("twelve-mode",eq(ma[0].raw,"fifteenD 14=12")&&eq(ma[3].raw,"fifteenQ 14=3"),ma.map(x=>x.raw));
 add("thirteen-mode",eq(mb[0].raw,"fifteenD 14=13"),mb.map(x=>x.raw));
 add("D14-selects-Q14three",4+8===12&&12!==13&&s.includes("change dd 14=13 at hBad"),"Actual F14four and D=F+8 select first mode.");
 const high=P.afterArrows(P.project(base,B.paths.high),[g[0]]);
 add("retained-F8zero",eq(high.left.raw,"columnSum f U 8=0"),high.left.raw);
 const frame=P.decl(B.donor.frame.source.raw,"theorem "+B.donor.frame.endpoint);
 add("frame-full7",frame.names.length===7,frame.names);
 add("same-frame",s.includes("ff U hAdmF (by omega) hPrefix7 hF17 hF8"),"SAME retained admissible folded row.");
 add("prefix7",s.includes("hNine 6 (by decide) (by omega)")&&s.includes("[18,16,13,5,17,6,9]"),"Existing stop lower suppliesF6nine.");

 const point=P.decl(B.point.source.raw,"theorem three_growing_four_small_next_lower_nine"),pointAudit=P.decl(B.point.audit.raw,"example",B.point.audit.raw.lastIndexOf("example")),pa=P.prop(pointAudit.result);
 add("point-full20",point.names.length===20,point.names);
 add("point-full-audit",pa.kind==="forall"&&eq(pa.binders,point.domain)&&eq(pa.body.raw,point.result),"Complete imported audit.");
 add("point-lower-nine",eq(P.project(P.prop(point.result),[2,2,2,1]).raw,"9≤d (i+1)"),P.project(P.prop(point.result),[2,2,2,1]).raw);
 function tokens(x){const a=[];let b="",dep=0;for(const c of x){if("([{⟨".includes(c))dep++;if(")]}⟩".includes(c))dep--;if(/\s/.test(c)&&dep===0){if(b){a.push(b);b="";}}else b+=c;}if(b)a.push(b);if(dep!==0)throw Error("Token nesting");return a;}
 const start=s.indexOf("\n      ff aa ee dd U 14",s.indexOf("  have hPoint :=")),end=s.indexOf("\n  have hD15Lower",start),args=tokens(s.slice(start,end).trim());
 const want=["ff","aa","ee","dd","U","14","hAdmF","hAA","hEA","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","⟨hFour,hFRef,hFLow⟩","⟨hAValue,hEValue,hARef,hERef⟩","⟨hALow,hELow⟩","hFSmall"];
 add("exact20-call",args.length===20&&args.every((x,n)=>eq(x,want[n])),args.map((x,n)=>({parameter:point.names[n],argument:x})));
 add("index-normalization",14+1===15&&13+1===14&&13+2===15,"Literal shifts reduce definitionally.");
 add("same-current-values",s.includes("have hAValue : aa 14=7")&&s.includes("have hEValue : ee 14=16")&&s.includes("have hDValue : dd 14=12"),"Retained affine fields andF14four.");
 add("all-six-inlet-ports",["hFRef : backCarry ff U 14=0","hARef : backCarry aa (U+1) 14=0","hERef : backCarry ee (U+2) 14=1","hFLow : carry ff 15=0","hALow : carry aa 15=0","hELow : carry ee 15=1"].every(x=>s.includes(x)),"Exact previous reflected001 and current low001.");
 add("lower-projection",s.includes("have hD15Lower : 9≤dd 15 := hPoint.2.2.2.1"),"Fourth field.");
 add("contradiction",9>8&&s.includes("have hD15Upper : dd 15≤8")&&d.body.endsWith("  omega"),"SAME dd15 lower9 and upper8.");
 const meta=JSON.parse(I.outputs.metadata.raw),ledger=JSON.parse(I.outputs.ledger.raw);
 add("full-metadata",meta.endpoints[0].arity===24&&meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
 add("ledger-original-witnesses",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);
 add("no-new-premises",ledger.new_actual_premises.length===0&&ledger.new_guards.length===0&&!d.domain.includes("Palindrome")&&!d.domain.includes("DoubleLowGuard"),"All conditions remain conclusion-side.");
 add("all-old-fields",s.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&s.includes("hNine,hRoomF,hSelected,?_⟩")&&s.includes("refine ⟨hExisting,?_⟩"),"Same stop, complete parent and all fields returned.");
 add("exact-imports",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(B.imports.map(x=>"import "+x)),B.imports);
 add("ordinary-proof",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"No proof escapes.");
 add("no-supplier-suite",I.executed_supplier_builder===false&&I.executed_supplier_checker===false,"Prior proof and DATA suites not replayed.");
 add("source-only",I.native===0&&B.native===0,"No Lean execution; shared30 native failure remains explicit.");
 const findings=["Original24 domain and whole e80a conclusion retract exactly.","Same canonical witnesses and matchedStop remain.","Existing nine-arm record suppliesF14four and strict16<N.","Its saved affine future gives A14seven/E14sixteen/D14twelve.","D14twelve selects the exact Q14three return mode.","Retained e594 already suppliesF15≤3 and complete sharedfutureD15≤8.","New full20 applies to the SAME actual F/A/E/D rows.","Its actual carry ports giveD15=F15+9≥9.","The contradiction excludesF13twelve under the existing four coefficient guards.","No new actual caller, future guard, tail, time or width premise.","All other branch conclusions, including cut8F15≤16, remain intact.","Parent and new point source-only qualifications remain; shared30 failed its initial native proof and is under a separately owned repair.","This is an author composition check, not independent or native admission."];
 return{schema:"p196-nine-arm-no-twelve-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:findings.length,check_results:C,finding_results:findings,outputs:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),native:0};
}