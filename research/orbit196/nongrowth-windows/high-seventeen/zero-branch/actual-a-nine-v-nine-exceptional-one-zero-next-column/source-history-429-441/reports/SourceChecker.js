function declaration(body,name,kind="theorem"){
 const re=new RegExp("^(?:private )?"+kind+" "+name+"\\b","m"),m=re.exec(body);if(!m)throw Error("missing "+name);
 const start=m.index,endHeader=body.indexOf(":= by",start);
 if(endHeader<0)throw Error("header "+name);
 const type=body.slice(start+m[0].length,endHeader).trim();
 let depth=0,colon=-1;for(let k=0;k<type.length;k++){if("([{".includes(type[k]))depth++;if(")]}".includes(type[k]))depth--;if(type[k]===":"&&depth===0){colon=k;break;}}
 const header=type.slice(0,colon).trim(),result=type.slice(colon+1).trim();let args=[];
 for(let k=0;k<header.length;k++)if(header[k]==="("){let dep=1,j=k+1;for(;j<header.length&&dep;j++){if(header[j]==="(")dep++;if(header[j]===")")dep--;}const g=header.slice(k+1,j-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));k=j-1;}
 let pend=body.slice(endHeader+5).search(/^\s*(?:private (?:theorem|def)|theorem |#print|end )/m);
 const proofEnd=pend<0?body.length:endHeader+5+pend;
 return {name,type,header,result,args,proof:body.slice(endHeader+5,proofEnd).trim(),start,end:proofEnd};
}
function terms(s){const out=[];let cur="",d=0;for(const c of s){if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(/\s/.test(c)&&d===0){if(cur){out.push(cur);cur="";}}else cur+=c;}if(cur)out.push(cur);if(d!==0)throw Error("unbalanced operand");return out;}
function checkActualV9OneZeroNextColumn13Source(input,U){
 const checks=[];
 function ck(label,ok,detail=null){checks.push({label,pass:!!ok,detail});}
 function rec(b){return U.rawIdentity(U.utf8Encode(b,33554432));}
 function same(a,b){return a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;}
 function w(role){const p=input.refs[role];if(!p||!input.pool[p])throw Error("missing "+role);return input.pool[p];}
 function block(body,name){const m=new RegExp("^private (?:def|theorem) "+name+"\\b","m").exec(body);if(!m)throw Error(name);const tail=body.slice(m.index+m[0].length),j=tail.search(/^(?:private (?:def|theorem) |theorem |#print|end )/m);return body.slice(m.index,j<0?body.length:m.index+m[0].length+j).trimEnd()+"\n";}
 function balanced(s){s=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");const st=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==pairs[c])return false;}return st.length===0;}
 function examples(body){const ms=[...body.matchAll(/^example\n/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:body.indexOf("\n#print",m.index);const s=body.slice(m.index+8,end);return declaration("theorem audit_"+i+"\n"+s,"audit_"+i);});}
 const source=w("source").body,audit=w("audit").body,donor=w("donor_source").body,raw=w("raw_source").body,map=JSON.parse(w("map").body),history=JSON.parse(w("history").body);
 ck("source-only input schema",input.schema==="p196-root179-actual13-v9-one-zero-next-column-source-input-v1");
 for(const [pin,x]of Object.entries(input.pool))ck("whole body "+pin,same(rec(x.body),x.record)&&x.record.computed_git_blob===pin);
 for(const [role,pin]of Object.entries(input.refs))ck("resolved role "+role,!!input.pool[pin]);
 ck("selected source fixed",w("source").record.computed_git_blob==="7f659b1d5fd614d9fcbd00216370e8d978ead162");
 ck("selected audit fixed",w("audit").record.computed_git_blob==="d3d2dd465aee2f7f0284f3effd72a6b7adfd1373");
 ck("donor source fixed",w("donor_source").record.computed_git_blob==="f4e4e8f922727f0b3ce82eeac27e1ab31b186812");
 ck("donor audit fixed",w("donor_audit").record.computed_git_blob==="41a579d896d0b37961fb987e407fca9c944acf90");
 ck("closed donor peer index",w("donor_peer_index").record.computed_git_blob==="f34008d846a89e0af06360327f18f0a333016683");
 ck("closed donor peer review",w("donor_peer_review").record.computed_git_blob==="545b9a8d71e70a01000a55e82d486fb34aeaee93");
 ck("raw source fixed",w("raw_source").record.computed_git_blob==="e8b52ed7d961c5b0c52a992a20ac652c5b4279ca");
 ck("raw audit fixed",w("raw_audit").record.computed_git_blob==="15e55f4c7cdd7b047f496fb78eda14b818ee722c");
 ck("raw author index fixed",w("raw_author_index").record.computed_git_blob==="977d1b5a00ae831534ba9a8f04a94e37b192607f");
 const cs=declaration(source,input.endpoint),ds=declaration(donor,input.donor_endpoint),rs=declaration(raw,input.raw_endpoint);
 const mark="v 11=9 → q 14=9 →\n    ",cut=ds.result.indexOf(mark),prefix=ds.result.slice(0,cut+mark.length),whole=ds.result.slice(cut+mark.length);
 const transport=Function("return ("+map.literal_transport_source+");")(),ra=transport(rs.result);
 ck("literal original named7",cs.header===ds.header&&cs.args.length===7);
 ck("literal original6 branch inputs",cs.result.slice(0,prefix.length)===prefix);
 ck("full original13 accounting",map.original_top_level_arity===13&&map.actual_original_operands.length===13);
 ck("whole actual donor result retained",cs.result===prefix+"("+whole+") ∧\n    (s 14=1 → s 15=0 →\n    "+ra+")");
 ck("whole raw original63 result transported",map.whole_raw_result===rs.result&&map.whole_raw_actual_result===ra);
 ck("map complete new result",map.complete_result===cs.result&&map.whole_actual_donor_result===whole);
 ck("no new caller assumption",map.new_caller_assumptions.length===0);
 ck("six copied declarations",map.copied_declarations.length===6&&map.new_scalar_helpers.length===0);
 for(const d of map.copied_declarations){ck("literal copied helper "+d.name,block(source,d.name)===d.body&&block(donor,d.name)===d.body);ck("copied helper donor "+d.name,same(d.donor,w("donor_source").record));}
 const dp=ds.proof.slice(0,ds.proof.indexOf("  have hPrior :=")),cp=cs.proof.slice(0,cs.proof.indexOf("  have hWholeActual :="));
 ck("whole SAME frame and guards literal",cp===dp&&map.literal_frame_block===dp);
 ck("public proof map exact",map.complete_public_proof.trim()===cs.proof);
 ck("public solver absent",!/\b(?:omega|unfold|simp_all|aesop|native_decide|exact\?)\b/.test(cs.proof));
 const donorCallee=input.donor_module+"."+input.donor_endpoint,rawCallee=input.raw_module+"."+input.raw_endpoint;
 ck("one donor application",cs.proof.split(donorCallee).length===2);
 const start=cs.proof.indexOf(donorCallee),end=cs.proof.indexOf("  refine ⟨hWholeActual, ?_⟩",start),da=terms(cs.proof.slice(start+donorCallee.length,end).trim());
 const actual=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
 ck("exact15 donor operands",JSON.stringify(da)===JSON.stringify([...actual,"hVNine","hQExceptional"]));
 ck("original13 map operands",JSON.stringify(map.actual_original_operands)===JSON.stringify(actual));
 ck("one raw63 application",cs.proof.split(rawCallee).length===2);
 const rc=cs.proof.slice(cs.proof.lastIndexOf(rawCallee)+rawCallee.length).trim(),args=terms(rc);
 const oldRaw=ds.proof.slice(ds.proof.lastIndexOf("  exact\n")+8),oldArgs=terms(oldRaw.slice(oldRaw.indexOf("\n")+1).trim());
 ck("raw63 arity",rs.args.length===63&&args.length===63);
 ck("raw63 complete donor operands",JSON.stringify(args)===JSON.stringify(oldArgs));
 ck("raw63 ordered operand map",JSON.stringify(map.raw_ordered_arguments.map(x=>x.supplied))===JSON.stringify(args)&&map.raw_ordered_arguments.every((x,i)=>x.position===i+1&&x.name===rs.args[i]));
 ck("exact raw operand block",map.exact_raw_operand_block===rc);
 ck("S arrows introduced only after whole donor",cs.proof.includes("refine ⟨hWholeActual, ?_⟩\n  intro hSHOne hSKZero\n  exact"));
 const es=examples(audit);
 ck("two complete imported audits",es.length===2);
 ck("first audit whole type",es[0].type===cs.type);
 ck("second audit original header",es[1].header===ds.header);
 ck("second audit complete raw63 type",es[1].result===prefix+"s 14=1 → s 15=0 →\n    "+ra);
 const endpoint=input.module+"."+input.endpoint;
 const p0=es[0].proof.slice(es[0].proof.indexOf(endpoint)+endpoint.length).trim();
 ck("first audit all15 application",JSON.stringify(terms(p0))===JSON.stringify([...actual,"hVNine","hQExceptional"]));
 ck("second audit all17 projection",es[1].proof.includes(endpoint+"\n    "+actual.join(" ")+" hVNine hQExceptional).2 hSHOne hSKZero"));
 ck("audit original6 introductions",es.every(x=>x.proof.startsWith("intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only")));
 ck("source and audit bracket balance",balanced(source)&&balanced(audit));
 ck("source one public endpoint",(source.match(/^theorem /gm)||[]).length===1);
 ck("audit no solver",es.every(x=>!/\b(?:omega|unfold|aesop|native_decide)\b/.test(x.proof)));
 ck("source axiom query retained",source.includes("#print axioms "+input.endpoint));
 ck("audit axiom query retained",audit.includes("#print axioms "+endpoint));
 const donorImports=[...donor.matchAll(/^import (\S+)/gm)].map(m=>m[1]),newImports=[...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
 ck("imports preserve donor and add exact two dependencies",JSON.stringify(newImports)===JSON.stringify([...donorImports,input.donor_module,input.raw_module]));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("unchanged source/audit option "+option,source.includes("set_option "+option)&&audit.includes("set_option "+option)&&donor.includes("set_option "+option));
 ck("no new source admission",!/^\s*(?:axiom |sorry\b|admit\b|unsafe |partial |#eval|run_cmd)/m.test(source));
 ck("carryS12 precedes guard12",cp.indexOf("have hSLow12")<cp.indexOf("have hNextResidue"));
 ck("internal original guard range suppliers",cp.includes("scalar_actual_guard_thirteen W hRoom12")&&cp.includes("scalar_actual_guards_fourteen_fifteen W hRoom12"));
 ck("no guard17 construction",!cs.proof.includes("hGuards 17"));
 ck("column17 and next18 exact",ra.includes("d 17=9 ∨ d 17=14 ∨ d 17=16 ∨ d 17=17")&&ra.includes("s 17+9=q 17")&&ra.includes("carry q 18=1"));
 ck("all E/F phases retained",ra.includes("e 16=7 ∧ a 16=10")&&ra.includes("e 16=16 ∧ a 16=9")&&ra.includes("ff 16≤14"));
 ck("S/V reflected bits retained",ra.includes("backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1"));
 for(const role of ["inverse","donor_inverse"]){
  const inv=JSON.parse(w(role).body);
  ck(role+" counts",inv.pair_count===2&&inv.pairs.length===2&&inv.stage_count===inv.stages.length&&inv.position_count===inv.stages.length);
  for(const [pin,x]of Object.entries(inv.pool))ck(role+" whole body "+pin,same(rec(x.body),x.record)&&x.record.computed_git_blob===pin);
  for(let n=0;n<inv.pairs.length;n++){
   const p=inv.pairs[n],ss=inv.stages.filter(s=>s.pair===n),before=inv.pool[p.before.computed_git_blob].body,after=inv.pool[p.after.computed_git_blob].body;
   let f=before;for(const s of ss){if(f.slice(s.start_utf16,s.start_utf16+s.before_text.length)!==s.before_text)throw Error(role+" preimage");f=f.slice(0,s.start_utf16)+s.after_text+f.slice(s.start_utf16+s.before_text.length);}
   ck(role+" forward "+n,f===after&&same(rec(f),p.after));
   let r=after;for(const s of [...ss].reverse()){if(r.slice(s.start_utf16,s.start_utf16+s.after_text.length)!==s.after_text)throw Error(role+" postimage");r=r.slice(0,s.start_utf16)+s.before_text+r.slice(s.start_utf16+s.after_text.length);}
   ck(role+" reverse "+n,r===before&&same(rec(r),p.before));
  }
  ck(role+" selected after pair",same(inv.pairs[0].after,w("source").record)&&same(inv.pairs[1].after,w("audit").record));
 }
 ck("creation2/2/2",JSON.parse(w("inverse").body).stage_count===2);
 ck("donor2/7/7",JSON.parse(w("donor_inverse").body).stage_count===7);
 ck("no new scalar helper ledger",map.new_scalar_helpers.length===0);
 ck("truthful pending raw peer at source freeze",map.raw_status.state_at_source_freeze==="INDEPENDENT433_SOURCE_REVIEW_PENDING"&&map.raw_status.independent_review===null);
 ck("complete manual13 topics",map.manual_topics.length===13);
 ck("honest single source construction",history.complete_source_candidates===1&&history.selected_source_revisions===0&&history.selected_audit_revisions===0);
 ck("current native status absent",input.native_result===null&&input.object===null&&input.observed_axioms===null);
 ck("closed-operation slots zero",Object.values(input.operations).every(v=>v===0));
 return {schema:"p196-root179-actual13-v9-one-zero-next-column-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISONS",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,selected:input.selected,native_result:null,observed_axioms:null,qualification:"Source identity, interface, audit and inverse observations only. No Lean, raw theorem, old comparison or actual input was executed."};
}
