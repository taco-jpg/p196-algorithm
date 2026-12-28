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

function checkV9OneZeroNextColumn63Source(input,U){
 const checks=[];
 function ck(label,ok,detail=null){checks.push({label,pass:!!ok,detail});}
 function rec(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
 function same(a,b){return a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;}
 function w(role){const pin=input.refs[role];if(!pin||!input.pool[pin])throw Error("missing role "+role);return input.pool[pin];}
 function block(body,name){
  const m=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m").exec(body);
  if(!m)throw Error("missing block "+name);
  const tail=body.slice(m.index+m[0].length);
  const k=tail.search(/^(?:private (?:def|theorem) |theorem |end |#print)/m);
  return body.slice(m.index,k<0?body.length:m.index+m[0].length+k).trimEnd()+"\n";
 }
 function balanced(body){
  body=body.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
  const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(const c of body){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])return false;}}
  return stack.length===0;
 }
 ck("source-only input schema",input.schema==="p196-root179-v9-one-zero-next-column-full63-source-input-v1");
 for(const [pin,x] of Object.entries(input.pool))ck("whole body "+pin,same(rec(x.body),x.record)&&x.record.computed_git_blob===pin);
 for(const [role,pin] of Object.entries(input.refs))ck("resolved role "+role,!!input.pool[pin]);
 const source=w("source").body,audit=w("audit").body,parent=w("parent_source").body;
 const map=JSON.parse(w("map").body),inverse=JSON.parse(w("inverse").body),history=JSON.parse(w("history").body);
 const ps=declaration(parent,input.parent_endpoint),cs=declaration(source,input.endpoint);
 ck("selected source fixed",w("source").record.computed_git_blob==="e8b52ed7d961c5b0c52a992a20ac652c5b4279ca");
 ck("selected audit fixed",w("audit").record.computed_git_blob==="15e55f4c7cdd7b047f496fb78eda14b818ee722c");
 ck("parent source fixed",w("parent_source").record.computed_git_blob==="879d8760fb39d75a8f978d8520a34350d7484b0f");
 ck("parent audit fixed",w("parent_audit").record.computed_git_blob==="8d1420590ea56504fa64b7e91912693a7cc87cce");
 ck("closed parent peer index",w("parent_peer_index").record.computed_git_blob==="1a254a27b1d24e98b606f61ed4e2491c357878ba");
 ck("closed parent peer review",w("parent_peer_review").record.computed_git_blob==="454ad71f158dcb12ffdf84b99c67e01bf5981e6a");
 ck("literal original63 header",cs.header===ps.header);
 ck("original63 arity",cs.args.length===63&&ps.args.length===63);
 ck("original63 argument names and order",JSON.stringify(cs.args)===JSON.stringify(ps.args));
 ck("whole parent result literal",cs.result==="("+ps.result+") ∧\n    "+map.new_conclusion);
 ck("operand map whole parent",map.whole_parent_result===ps.result&&map.literal_header===ps.header);
 ck("ordered63 operand map",JSON.stringify(map.ordered_arguments.map(x=>x.name))===JSON.stringify(ps.args)&&map.ordered_arguments.every((x,i)=>x.position===i+1&&x.supplied===x.name));
 const parentCall=input.parent_module+"."+input.parent_endpoint;
 const callStart=cs.proof.indexOf("have hWhole := "+parentCall);
 const callEnd=cs.proof.indexOf("  refine ⟨hWhole, ?_⟩",callStart);
 ck("one exact parent invocation",cs.proof.split(parentCall).length===2&&callStart===0&&callEnd>0);
 const callArgs=cs.proof.slice(callStart+("have hWhole := "+parentCall).length,callEnd).trim().split(/\s+/);
 ck("all63 parent operands",JSON.stringify(callArgs)===JSON.stringify(ps.args));
 ck("complete public proof map",map.complete_public_proof.trim()===cs.proof);
 ck("public solver and unfold absent",!/\b(?:omega|unfold|simp_all|native_decide|exact\?|aesop)\b/.test(cs.proof));
 ck("single parent import",JSON.stringify([...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify([input.parent_module]));
 ck("single source endpoint",(source.match(/^theorem /gm)||[]).length===1);
 ck("no admitted source proof",!/^\s*(?:axiom |sorry\b|admit\b|unsafe |partial |#eval|run_cmd)/m.test(source));
 ck("no additional caller assumptions",map.new_assumptions.length===0);
 ck("source bracket balance",balanced(source));ck("audit bracket balance",balanced(audit));
 const aStart=audit.indexOf("example\n"),aEnd=audit.indexOf(" :=",aStart);
 ck("audit exact full63 type",aStart>=0&&aEnd>aStart&&audit.slice(aStart+8,aEnd).trim()===cs.type);
 const aCall=audit.slice(aEnd+3,audit.indexOf("\n#print",aEnd)).trim().split(/\s+/);
 ck("audit exact endpoint",aCall[0]===input.module+"."+input.endpoint);
 ck("audit all63 explicit operands",JSON.stringify(aCall.slice(1))===JSON.stringify(ps.args));
 ck("audit single import",JSON.stringify([...audit.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify([input.module]));
 ck("source axiom query text",source.includes("#print axioms "+input.module+"."+input.endpoint));
 ck("audit axiom query text",audit.includes("#print axioms "+input.module+"."+input.endpoint));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  ck("literal option source "+option,source.includes("set_option "+option));
  ck("literal option audit "+option,audit.includes("set_option "+option));
 }
 ck("eight copied declarations",map.copied_declarations.length===8);
 for(const d of map.copied_declarations){
  ck("literal donor declaration "+d.name,block(parent,d.name)===d.body&&block(source,d.name)===d.body);
  ck("copied declaration parent authority "+d.name,same(d.donor,w("parent_source").record));
 }
 ck("26 new scalar declarations",map.new_scalar_helpers.length===26);
 const privateNames=[...source.matchAll(/^private (?:def|theorem) (\w+)/gm)].map(m=>m[1]);
 ck("complete private declaration ledger",JSON.stringify(privateNames)===JSON.stringify([...map.copied_declarations.map(x=>x.name),...map.new_scalar_helpers.map(x=>x.name)]));
 for(const h of map.new_scalar_helpers){
  const b=block(source,h.name),d=declaration(source,h.name);
  const natValues=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("whole new helper "+h.name,b===h.body&&same(rec(b),h.record));
  ck("bounded scalar inlet "+h.name,natValues.length<=4&&JSON.stringify(natValues)===JSON.stringify(h.explicit_nat_values));
  ck("manual scalar implication recorded "+h.name,typeof h.manual_arithmetic==="string"&&h.manual_arithmetic.trim().length>0);
  ck("opaque small helper only "+h.name,d.proof==="omega");
 }
 ck("original incoming lows0011",JSON.stringify(map.exact_current_low_tuple)==="[0,0,1,1]");
 ck("original incoming reflected1101",JSON.stringify(map.exact_current_reflected_tuple)==="[1,1,0,1]");
 ck("exact incoming order",JSON.stringify(map.current_tuple_order)==='["d","u","r","q"]');
 ck("room source retained",map.indices.room_source==="parent fourth top-level conjunct i+7<L"&&ps.result.includes("backCarry v (L+4) (i+5)=0 ∧ i+7<L"));
 ck("room helper inlet",cs.proof.includes("scalar_t_indices L i hTRoom"));
 ck("Q predecessor joins",cs.proof.includes("[hTPred,hQJ,hBQJ,hLQT,hBQT,hLQN] using hQMap"));
 ck("S plus nine exact",map.new_conclusion.includes("s (i+7)+9=q (i+7)"));
 ck("all four D alternatives",map.new_conclusion.includes("d (i+7)=9 ∨ d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17"));
 ck("fifteen excluded by same Q lower bound",cs.proof.includes("small_small_r_q_false (r (i+7)) (q (i+7))")&&cs.proof.includes("hR hQLower hRc.2.2.2.2.1"));
 ck("D16 retained U pair",map.new_conclusion.includes("(u (i+7)=12 ∨ u (i+7)=13)"));
 ck("D17 retains R8 and R9 branches",map.new_conclusion.includes("r (i+7)=8 ∧ (q (i+7)=17 ∨ q (i+7)=18)")&&map.new_conclusion.includes("r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0"));
 ck("no new guard in conclusion",!map.new_conclusion.includes("Guard"));
 ck("no new FAE or SV equations",!/(?:f|a|e|v) \(i\+7\)|backCarry (?:s|v).*\(i\+8\)/.test(map.new_conclusion));
 ck("free-bit and realizability qualification",map.free_bits_preserved===true&&map.finite_realizability_claim===false);
 ck("whole2/2/2 inverse",inverse.pair_count===2&&inverse.stage_count===2&&inverse.position_count===2&&inverse.pairs.length===2&&inverse.stages.length===2);
 for(const [pin,x] of Object.entries(inverse.pool))ck("inverse whole body "+pin,same(rec(x.body),x.record)&&x.record.computed_git_blob===pin);
 for(let n=0;n<inverse.pairs.length;n++){
  const p=inverse.pairs[n],st=inverse.stages.filter(x=>x.pair===n),before=inverse.pool[p.before.computed_git_blob].body,after=inverse.pool[p.after.computed_git_blob].body;
  let f=before;for(const s of st){if(f.slice(s.start_utf16,s.start_utf16+s.before_text.length)!==s.before_text)throw Error("inverse before span");f=f.slice(0,s.start_utf16)+s.after_text+f.slice(s.start_utf16+s.before_text.length);}
  ck("forward whole creation "+n,f===after&&same(rec(f),p.after));
  let r=after;for(const s of [...st].reverse()){if(r.slice(s.start_utf16,s.start_utf16+s.after_text.length)!==s.after_text)throw Error("inverse after span");r=r.slice(0,s.start_utf16)+s.before_text+r.slice(s.start_utf16+s.after_text.length);}
  ck("reverse whole creation "+n,r===before&&same(rec(r),p.before));
 }
 ck("no parent source edit",inverse.dependency_edits.length===0);
 ck("honest construction history",history.construction.complete_source_candidates===1&&history.construction.selected_source_revisions===0&&history.construction.selected_audit_revisions===0);
 ck("manual15 topics preserved",map.manual_review_topics.length===15);
 ck("current native status absent",input.native_result===null&&input.object===null&&input.observed_axioms===null);
 ck("forbidden operations remain zero",Object.values(input.operations).every(x=>x===0));
 return {schema:"p196-root179-v9-one-zero-next-column-full63-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISONS",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,selected:input.selected,native_result:null,observed_axioms:null,qualification:"Text, identity, inverse and interface observations only; no Lean theorem, parent gate, finite search, native process or actual input was invoked."};
}
