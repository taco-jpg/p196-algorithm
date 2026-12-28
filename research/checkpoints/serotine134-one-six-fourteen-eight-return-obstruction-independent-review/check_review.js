function checkReturnObstructionReview(I,B,H) {
 const checks=[],evidence={}; const ok=(id,value,detail)=>checks.push({id,pass:!!value,...(detail===undefined?{}:{detail})});
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const json=n=>JSON.parse(B[n]),compact=s=>s.replace(/\s+/g," ").trim();
 const declarations=s=>{
  const m=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];
  return m.map((x,i)=>{
   let end=i+1<m.length?m[i+1].index:s.indexOf("\nend ",x.index);if(end<0)end=s.length;
   const full=s.slice(x.index,end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()+"\n";
   return{name:x[3],kind:x[2],private:!!x[1],full};
  });
 };
 const raw=(s,name)=>{const m=new RegExp("^theorem "+name+"\\b","m").exec(s);if(!m)throw Error("missing public "+name);const start=m.index+m[0].length,end=s.indexOf(":=",start);if(end<0)throw Error("missing proof");return s.slice(start,end);};
 const argumentsOf=t=>{
  let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;
   const start=++i;let depth=1;for(;i<t.length&&depth;i++){if(t[i]==="(")depth++;if(t[i]===")")depth--;}
   if(depth)throw Error("unclosed binder");const group=t.slice(start,i-1),colon=group.indexOf(":");
   if(colon<0)throw Error("binder colon");out.push(...group.slice(0,colon).trim().split(/\s+/));
  }return out;
 };
 const examples=s=>[...s.matchAll(/^example\b/gm)].map((m,i,all)=>{
  const start=m.index+m[0].length,end=s.indexOf(":=",start),stop=i+1<all.length?all[i+1].index:s.indexOf("\n#print",end);
  return{raw:s.slice(start,end),proof:s.slice(end,stop<0?s.length:stop)};
 });
 const source=B.source,audit=B.audit,A=json("api"),D=json("dependency_bindings"),decl=declarations(source);
 const block=n=>{const x=decl.find(x=>x.name===n);if(!x)throw Error("missing declaration "+n);return compact(x.full);};
 for(const[n,r]of Object.entries(I.references))ok("complete-reference:"+n,eq(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 for(const[n,r]of Object.entries(I.custody))ok("saved-metadata-pin:"+n,eq(H(r.body),r.pin));
 const meta=n=>JSON.parse(I.custody[n].body),core=meta("meta_core"),author=meta("meta_author"),final=meta("meta_final");
 ok("actual-source-identity",core.sha===I.reviewed_commit&&core.tree.sha==="01b500eabef602f9312ef59fca3512deee211f23");
 ok("actual-author-parent",author.sha===I.author_commit&&eq(author.parents.map(p=>p.sha),[core.sha]));
 ok("actual-final-parent",final.sha===I.author_final&&eq(final.parents.map(p=>p.sha),[author.sha]));
 for(const kind of ["source","audit"]){
  const origin=I[kind+"_origin"],name=origin.path.split("/").at(-1);
  ok("origin-pin:"+kind,origin.commit===core.sha&&eq(H(B[kind]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
  for(const where of ["core_sources","final_sources"]){
   const rows=meta(where),leaf=rows.find(x=>x.name===name);
   ok("actual-leaf:"+where+":"+kind,rows.length===2&&leaf?.sha===origin.git_blob&&leaf?.size===origin.bytes);
  }
 }
 const status=json("source_status"),oldStatus=json("core_status"),binding=json("author_binding"),receipt=json("author_receipt");
 const normalized=JSON.parse(JSON.stringify(status));normalized.source_commit=oldStatus.source_commit;normalized.source_identity_binding_pending=oldStatus.source_identity_binding_pending;normalized.source_api_review_status=oldStatus.source_api_review_status;
 ok("documentary-status-only-binding",eq(normalized,oldStatus)&&status.source_commit===core.sha&&status.source_identity_binding_pending===false);
 ok("author-current-binding",binding.source_core===core.sha&&eq(binding.source_api,A)&&binding.native_acceptance===false);
 ok("author-receipt-current-and-original-status",receipt.source_core===core.sha&&receipt.author_commit===author.sha&&receipt.own_readback_versions.some(x=>x.git_blob===H(B.core_status).git_blob)&&receipt.own_readback_versions.some(x=>x.git_blob===H(B.source_status).git_blob));
 ok("author-evidence-separate",binding.author_checks_passed===64&&binding.author_checks_failed===0&&I.operations.author_checker_executions===0);
 ok("source-declaration-count",decl.length===26&&decl.filter(x=>x.private).length===22&&decl.filter(x=>!x.private).length===4);
 ok("module-namespace",source.includes("namespace "+I.module+"\n")&&source.includes("\nend "+I.module+"\n"));
 ok("exact-four-imports",eq([...source.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),D.direct_imports.map(x=>x.module)));
 ok("single-audit-import",eq([...audit.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),[I.module]));
 const noComments=source.replace(/\/-[\s\S]*?-\//g,"");
 ok("no-admission-or-execution-shortcut",!/\b(sorry|admit|unsafe|partial|native_decide)\b|^\s*(axiom|opaque|#eval|#reduce|run_cmd)\b/m.test(noComments));
 ok("declared-options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
 ok("audit-options",audit.includes("set_option autoImplicit false\nset_option Elab.async false"));
 const endpoints=Object.keys(A.raw_public_types),publicNames=decl.filter(x=>!x.private).map(x=>I.module+"."+x.name),exp=examples(audit);
 ok("all-four-public-endpoints",eq(endpoints,publicNames)&&exp.length===4);
 ok("numeric-four-imported-types",A.explicit_imported_types===4&&A.full_type_count===4&&A.full_endpoint_count===4);
 const rawLengths=[181,192,220,218],counts=[7,8,9,9],rawPublic={},rawAudit={},callerMap={};
 for(let i=0;i<endpoints.length;i++){
  const e=endpoints[i],n=e.slice(I.module.length+1),r=raw(source,n),ar=exp[i].raw,args=argumentsOf(r);
  rawPublic[e]=r;rawAudit[e]=ar;callerMap[e]=args;
  ok("complete-public-raw:"+n,r===A.raw_public_types[e]&&H(r).bytes===rawLengths[i]);
  ok("complete-imported-raw:"+n,ar===r&&ar===A.raw_expanded_types[e]);
  ok("full-trimmed-maps:"+n,r.trim()===A.full_public_types[e]&&ar.trim()===A.full_expanded_types[e]);
  ok("explicit-callers:"+n,args.length===counts[i]&&eq(args,A.argument_order[e])&&A.explicit_argument_counts[e]===counts[i]);
  ok("whole-imported-application:"+n,compact(exp[i].proof)===":= by exact "+e+" "+args.join(" "));
 }
 const sourcePrints=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),auditPrints=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ok("exact-selected-axiom-commands",eq(sourcePrints,endpoints)&&eq(auditPrints,endpoints));
 ok("qualified-commands-after-namespace",source.indexOf("\n#print axioms")>source.indexOf("\nend "+I.module));
 evidence.public_contract={raw_type_bytes:rawLengths,trimmed_type_bytes:endpoints.map(e=>H(rawPublic[e].trim()).bytes),callers:counts,endpoints};
 const donors=declarations(B.donor_source);
 for(const h of I.helper_bindings){
  const current=decl.find(x=>x.name===h.name),previous=donors.find(x=>x.name===h.name);
  ok("literal-whole-donor:"+h.name,!!current&&!!previous&&current.private&&current.full===previous.full&&eq(H(current.full),h.pin)&&h.literal===true);
 }
 ok("thirteen-donor-scope",I.helper_bindings.length===13&&eq(I.helper_bindings.map(x=>x.name),D.literal_utility_donor.names)&&D.literal_utility_donor.imported===false);
 const DR=json("donor_review");
 ok("actual-donor-genuine",DR.schema==="p196-independent-source-api-review-v1"&&DR.status==="SOURCE_API_PASS_NATIVE_PENDING"&&DR.reviewed_commit===I.dependency_status.utility_donor.source_commit&&DR.checks_passed===77&&DR.checks_failed===0&&DR.native_acceptance===false&&eq(H(B.donor_source),{bytes:DR.source.bytes,sha256:DR.source.sha256,git_blob:DR.source.git_blob}));
 ok("donor-genuine-seal",meta("donor_review_meta").sha===I.dependency_status.utility_donor.report_commit&&eq(meta("donor_final_meta").parents.map(p=>p.sha),[I.dependency_status.utility_donor.report_commit]));
 const BR=json("bound_review"),boundEndpoint=I.supplier_interfaces.bound.module+"."+I.supplier_interfaces.bound.endpoint;
 ok("actual-bound-genuine",BR.schema==="p196-independent-source-api-review-v1"&&BR.status==="SOURCE_API_PASS_NATIVE_PENDING"&&BR.reviewed_commit===I.dependency_status.bound.source_commit&&BR.checks_passed===130&&BR.checks_failed===0&&BR.native_acceptance===false);
 ok("bound-genuine-seal",meta("bound_review_meta").sha===I.dependency_status.bound.report_commit&&eq(meta("bound_final_meta").parents.map(p=>p.sha),[I.dependency_status.bound.report_commit]));
 for(const k of ["source","audit"])ok("bound-genuine-pair:"+k,eq(H(B["bound_"+k]),{bytes:BR[k].bytes,sha256:BR[k].sha256,git_blob:BR[k].git_blob}));
 const boundRaw=raw(B.bound_source,I.supplier_interfaces.bound.endpoint),boundAudit=examples(B.bound_audit)[1].raw;
 ok("complete-bound-interface",boundRaw===I.supplier_interfaces.bound.raw_type&&boundRaw===boundAudit&&boundRaw===BR.raw_public_types[boundEndpoint]&&H(boundRaw).bytes===239&&argumentsOf(boundRaw).length===7);
 const parentRaw=raw(B.task32_source,I.supplier_interfaces.task32.endpoint),parentAudit=examples(B.task32_audit)[0].raw;
 ok("complete-task32-interface",parentRaw===I.supplier_interfaces.task32.raw_type&&parentRaw===parentAudit&&H(parentRaw).bytes===1154&&argumentsOf(parentRaw).length===9);
 for(const row of I.supplier_interfaces.foundation)ok("accepted-foundation-interface:"+row.name,B.foundation.includes(row.statement)&&eq(H(row.statement),row.pin));
 for(const [ref,row]of [["foundation",D.direct_imports[0]],["prefix_obstruction",D.direct_imports[1]],["bound_source",D.direct_imports[2]],["task32_source",D.direct_imports[3]]])ok("direct-import-authority:"+ref,eq(H(B[ref]),row.hash)&&I.references[ref].commit===row.ref&&I.references[ref].path===row.path);
 for(const name of ["bound_source","task32_source"])ok("supplier-direct-import-closure:"+name,eq([...B[name].matchAll(/^import (\S+)$/gm)].map(m=>m[1]),D.direct_imports.slice(0,2).map(x=>x.module)));
 ok("bound-consumed-on-same-row",block("actual196_two_thirteen_third_le_eleven").includes("OneSixHighThirdIncomingBound.actual196_one_six_high_third_bounds (k-1) W p hcanP hW hp0' hp1').1"));
 ok("bound-same-width-and-cut",block("actual196_two_thirteen_third_le_eleven").includes("simpa only [nextWidth,if_pos hng] using hnext")&&block("actual196_two_thirteen_third_le_eleven").includes("ng_cell q W 2 0 1 (columnSum d W 2)")&&block("actual196_two_thirteen_third_le_eleven").includes("change q 2 ≤ 15 at hcap"));
 ok("growing-two-thirteen-excluded-before-substitution",block("actual196_two_thirteen_third_le_eleven").indexOf("growing_two_thirteen_impossible")<block("actual196_two_thirteen_third_le_eleven").indexOf("subst L"));
 ok("ten-five-branches-exhaustive",block("incoming_ten_five_eighteen_impossible").includes("by_cases hng : carry p L = 0")&&block("incoming_ten_five_eighteen_impossible").includes("ng_cell p L 2 0 1 18")&&block("incoming_ten_five_eighteen_impossible").includes("exact growing_ten_five_eighteen_impossible"));
 ok("growing-ten-five-normalizes-ports",block("growing_ten_five_eighteen_impossible").includes("simpa only [Nat.reduceAdd,hh1] using hb1")&&block("growing_ten_five_eighteen_impossible").includes("rw [h2,hp1,hl2] at he2")&&block("growing_ten_five_eighteen_impossible").includes("(15+carry p (L-2))%10 ≤ 6"));
 ok("five-seven-binary-third-split",block("five_seven_nine_third_scalar").includes("rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega"));
 ok("five-seven-growing-delayed-lower-bound",block("growing_five_seven_nine_four_impossible").includes("five_seven_second_scalar")&&block("growing_five_seven_nine_four_impossible").includes("five_seven_nine_third_scalar")&&block("growing_five_seven_nine_four_impossible").includes("6 ≤ (7+9*b+c)%10"));
 ok("five-seven-nongrowing-cells",block("incoming_five_seven_nine_four_profile").includes("ng_cell p L 1 0 1 7")&&block("incoming_five_seven_nine_four_profile").includes("ng_cell p L 2 1 1 9")&&block("incoming_five_seven_nine_four_profile").includes("p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 14"));
 ok("high-ten-growing-excluded",block("incoming_ten_fourteen_eighteen_nine_profile").includes("growing_ten_second_le_nine")&&block("incoming_ten_fourteen_eighteen_nine_profile").includes("carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 7 ∧ p 2 = 9 ∧ p 3 = 4"));
 for(const item of [
 ["actual196_ten_fourteen_eighteen_nine_impossible","actual196_five_seven_nine_four_impossible (k-1) W p hcanP hW hp0 hp1 hp2 hp3"],
 ["actual196_five_seven_nine_four_impossible","actual196_two_thirteen_third_le_eleven (k-1) W p hcanP hW hp0 hp1"]]){
  ok("same-nongrowing-actual-call:"+item[0],block(item[0]).includes(item[1])&&block(item[0]).includes("subst L")&&block(item[0]).includes("simpa only [nextWidth,if_pos hng] using hnext"));
 }
 const finalBlock=block("actual196_one_six_fourteen_eight_impossible");
 ok("task32-complete-caller-order",finalBlock.includes("OneSixFourteenEightIncoming.actual196_one_six_fourteen_eight_incoming k W d hcanon hW h0 h1 h2 h3"));
 ok("task32-both-bits-retained",finalBlock.includes("have ha01 : a = 0 ∨ a = 1")&&finalBlock.includes("rcases ha01 with rfl | rfl"));
 ok("task32-same-predecessor-both-arms",finalBlock.includes("actual196_ten_five_eighteen_impossible (k-1) (W-1) p hcanP")&&finalBlock.includes("actual196_ten_fourteen_eighteen_nine_impossible (k-1) (W-1) p hcanP"));
 ok("task32-width-six-consumed",finalBlock.includes("obtain ⟨hW6,_hk,_hless,p,a,ha,hcanP")&&parentRaw.includes("6 ≤ W ∧ 0 < k ∧ (k-1) < k")&&parentRaw.includes("Canonical (orbit 196 (k-1)) p (W-1)"));
 ok("task32-all-port-fields-read",parentRaw.includes("[10,5+9*a,18,9]")&&parentRaw.includes("[0,1,a,1,1]")&&parentRaw.includes("[1,a,1,0,0]")&&parentRaw.includes("∀ i : Nat, i < W"));
 // Independent finite checks are confined to the new bounded natural scalar obligations.
 // These tables are necessary local equations, not canonical digit strings or orbit witnesses.
 const bits=[0,1],xs=Array.from({length:19},(_,i)=>i);
 const ngRows=(lo,hi,wanted,maxX=18)=>{
  const out=[];for(let x=0;x<=maxX;x++)for(const a of bits)for(const b of bits){
   if(a!==Math.floor((x+lo)/10)||hi!==Math.floor((x+b)/10))continue;
   const y=2*x+lo+b-10*(a+hi);if(y<0||(wanted!==null&&y!==wanted))continue;out.push({x,a,b,y});
  }return out;
 };
 const head=[];for(const x of xs)for(const a of bits)for(const b of bits)if(10+10*a===x+1&&1===Math.floor((x+b)/10))head.push({x,a,b});
 ok("scalar:growing-ten-head",eq(head,[{x:9,a:0,b:1}]));
 const five=[];for(const x of xs)for(const b of bits)if(1===Math.floor((x+b)/10)&&x%10===5)five.push({x,b});
 ok("scalar:growing-ten-five-second",five.length===2&&five.every(r=>r.x===15));
 const thirdMax=Math.max(...xs.flatMap(x=>bits.map(b=>(x+1)%10+(15+b)%10)));
 ok("scalar:growing-ten-five-third-upper",thirdMax===15);
 ok("scalar:nongrowing-ten-five-third18-impossible",ngRows(0,1,18).length===0);
 const seconds=[];for(const x of xs)for(const a of bits)for(const b of bits)if(a===Math.floor((x+b)/10)&&7===(x+1)%10+(14+a)%10)seconds.push({x,a,b});
 ok("scalar:five-seven-second-both-wraps",seconds.length===4&&seconds.every(r=>r.x===2+9*r.a)&&seconds.some(r=>r.a===0)&&seconds.some(r=>r.a===1));
 const thirds=[];for(const x of xs)for(const a of bits)for(const b of bits)for(const c of bits)if(b===Math.floor((x+c)/10)&&9===(x+a)%10+(2+9*a+b)%10)thirds.push({x,a,b,c});
 ok("scalar:five-seven-nine-third-all-bit-cases",thirds.length===8&&thirds.every(r=>r.x===7+9*r.b)&&bits.every(a=>bits.every(b=>thirds.some(r=>r.a===a&&r.b===b))));
 const delayed=bits.flatMap(b=>bits.map(c=>({b,c,value:(7+9*b+c)%10})));
 ok("scalar:growing-five-seven-nine-four-excluded",Math.min(...delayed.map(x=>x.value))===6&&delayed.every(x=>x.value>4));
 ok("scalar:nongrowing-second-seven",eq(ngRows(0,1,7),[{x:13,a:1,b:1,y:7}]));
 ok("scalar:nongrowing-third-nine",eq(ngRows(1,1,9),[{x:14,a:1,b:0,y:9}]));
 const capped=ngRows(0,1,null,15);
 ok("scalar:actual-two-thirteen-third-cap",capped.length>0&&capped.every(r=>r.y<=11));
 ok("scalar:cap-retains-nine-wrap",capped.some(r=>r.x===9&&r.a===0&&r.b===1&&r.y===9));
 ok("scalar:eleven-boundary-retained",capped.some(r=>r.x===15&&r.a===1&&r.b===1&&r.y===11));
 evidence.scalar_obligations={growing_ten_head:head,growing_ten_five_second:five,growing_ten_five_third_max:thirdMax,five_seven_second:seconds,five_seven_nine_third:thirds,delayed_fourth:delayed,nongrowing_seven:ngRows(0,1,7),nongrowing_nine:ngRows(1,1,9),capped_third:capped,qualification:"Only new bounded scalar implications, with every binary choice retained. No orbit, digit-string, accepted proof, author checker or retained census execution."};
 ok("native-pending-and-no-actions",Object.values(I.operations).every(x=>x===0)&&status.native_acceptance===false&&A.native_acceptance===false&&I.dependency_status.bound.native_acceptance===false&&I.dependency_status.task32.native_acceptance===false);
 ok("task32-scope-qualified",I.dependency_status.task32.whole_review_owner==="Root95"&&I.dependency_status.task32.genuine_report===null&&I.dependency_status.task32.status==="SOURCE_API_GENUINE_REVIEW_IN_PROGRESS");
 return{schema:"p196-independent-source-api-review-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,evidence};
}
