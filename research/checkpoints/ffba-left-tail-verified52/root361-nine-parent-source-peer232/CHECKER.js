function checkNineParentObstruction(I,B,H) {
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(topic,key,ok)=>{rows.push({topic,key,ok:!!ok});if(!ok)throw Error(topic+": "+key);};
 const idok=(x,t)=>x.git_blob===H.ident(t).git_blob&&x.sha256===H.ident(t).sha256&&x.bytes===H.ident(t).bytes;
 ck("identity","selected source",I.source.identity.git_blob==="bd1e5f2560a223b948c44cf2f289e1e5c375eced"&&idok(I.source.identity,I.source.text));
 ck("identity","selected driver",I.driver.identity.git_blob==="baf7e5ec3633e383ac7f71556653bd4d734037b3"&&idok(I.driver.identity,I.driver.text));
 ck("identity","complete mandatory parent bank",idok(I.mandatory_parent_bank_identity,JSON.stringify(B,null,2)+"\n"));
 for(const [name,r] of [["parent",I.direct_parent],["peer",I.parent_source_peer],["API",I.mandatory_parent_API],["route",I.mandatory_parent_route]])ck("identity",name,idok(r.identity,r.text));
 ck("qualification","parent exact e78",I.direct_parent.identity.git_blob==="e78c3fe3e5c29ba7fbefb27b5476fa4645fd1834");
 ck("qualification","closed source peer",I.parent_source_peer.identity.git_blob==="2a3f69182ec3a294329c1fd5e7fde41f37773b92");
 const owners=[...B.project_owners,...B.std_owners,I.direct_parent];
 for(const o of owners)ck("complete owners",o.module||o.identity.git_blob,idok(o.identity,o.text));
 for(const c of [...B.contracts,...I.additional_contracts]){
  const o=owners.find(o=>o.identity.git_blob===c.owner.git_blob);
  ck("contracts",c.key,!!o&&o.text.slice(c.start,c.end)===c.text&&idok(c.identity,c.text));
 }
 const src=I.source.text,drv=I.driver.text;
 ck("source","sole project import",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.OriginalCountObserver.QuietGapInverseStock"]));
 ck("source","no proof escape",!/^\s*(?:axiom|unsafe)\b|\b(?:sorry|admit|native_decide)\b|#(?:eval|reduce)\b/m.test(src));
 ck("source","original resource options",src.includes("set_option maxRecDepth 10000")&&src.includes("set_option maxHeartbeats 3000000"));
 const names=["nine_parent_predecessor_prefix","nine_parent_no_two_original_steps","nine_parent_not_history_two"];
 ck("public types","three endpoints",eq(I.public_contracts.map(c=>c.name),names));
 const prefix="P196.OriginalCountObserver.QuietGapNineParentObstruction";
 for(const c of I.public_contracts){
  ck("public types",c.name+" complete source",src.includes(c.full_declaration)&&idok(c.identity,c.full_declaration));
  ck("public types",c.name+" complete driver",drv.includes(c.public_type+" :="));
  ck("public types",c.name+" source binding",drv.includes("QuietGapNineParentObstruction."+c.name));
  ck("public types",c.name+" fully qualified",c.qualified_name===prefix+"."+c.name);
 }
 ck("audits","source literal order",eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names));
 ck("audits","driver literal order",eq([...drv.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names));
 ck("audits","wrapper namespace",drv.includes("namespace "+prefix+"Audit"));
 function declaration(t,n){const re=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m"),m=re.exec(t);if(!m)throw Error(n);const end=t.indexOf("\n\n",t.indexOf(" := by",m.index)+6);return t.slice(m.index,end).replace(/^private /,"");}
 ck("reused body","ready_pair_path literal",declaration(src,"ready_pair_path")===declaration(I.direct_parent.text,"ready_pair_path"));
 const P=I.finite_prefix_specs;
 ck("finite scope","both original overflow bits",eq(P.initial_bits,[0,1]));
 ck("finite scope","complete nineteen-symbol alphabet",eq(P.symbols,Array.from({length:19},(_,i)=>i)));
 ck("finite scope","true terminal extra bound",P.max_terminal_extra===1);
 ck("finite scope","fixed twelve output cap",eq(P.output_cap,[17,0,1,2,0,0,0,0,2,1,0,17]));
 ck("finite scope","fixed twelve input cap",eq(P.forced_input_cap,[8,10,0,1,0,0,0,0,1,0,10,8]));
 ck("finite scope","forbidden six-prefix",eq(P.forbidden_cap,[8,10,0,1,0,0]));
 ck("finite scope","source definitions exact",src.includes("["+P.output_cap.join(",")+"]")&&src.includes("["+P.forced_input_cap.join(",")+"]")&&src.includes("["+P.forbidden_cap.join(",")+"]"));
 const M=eval("("+I.original_model.text+")")();
 ck("original model","complete model bytes",idok(I.original_model.identity,I.original_model.text)&&I.original_model.identity.git_blob==="29e8d99985159d8aff0d1bce719b3f8ff93cfb32");
 let transition_tests=0;
 function scan(b,cap){
  let ps=[{s:M.init(b),xs:[]}],counts=[];
  for(const y of cap){const ns=[];for(const p of ps)for(const q of P.symbols)for(const hi of [0,1]){
   transition_tests++;
   if(M.trans(p.s,q,hi)&&M.emit(p.s,q,hi)===y)ns.push({s:M.next(p.s,q,hi),xs:p.xs.concat(q)});
  }ps=ns;counts.push(ps.length);}
  return{counts,paths:ps};
 }
 const finite=[];
 for(const b of P.initial_bits){
  const a=scan(b,P.output_cap),f=scan(b,P.forbidden_cap);
  ck("finite exact prefix","nine cap counts "+b,eq(a.counts,P.initial_prefix_counts[b]));
  ck("finite exact prefix","forbidden cap counts "+b,eq(f.counts,P.forbidden_prefix_counts[b]));
  ck("finite exact prefix","all original inputs forced "+b,a.paths.every(p=>eq(p.xs,P.forced_input_cap)));
  ck("finite exact prefix","no forbidden prefix inputs "+b,f.paths.length===0);
  finite.push({initial_overflow:b,nine:a,forbidden:f});
 }
 const gp={pairs:[8,10,0,1,0,0,0,0,1,0,10,8,4,14],center:null};
 const np1={pairs:[17,0,1,2,0,0,0,0,2,1,0,17,9,9],center:null};
 ck("scope witness","H1 cannot replace H2",M.ready(gp)&&eq(M.step(gp),np1)&&M.value(gp)%11n===0n);
 ck("original path attachment","extra bounded before prefix split",src.includes("Nat.le_trans hextra hsuffix")&&src.includes("terminalExtra t w.center"));
 ck("original path attachment","two SAME original words",src.includes("hqp : stepWord q = p")&&src.includes("hpn : stepWord p = nineParent k"));
 ck("original path attachment","Ready for both predecessors",src.includes("(hq : Ready q) (hp : Ready p)"));
 ck("original history","exact depth two",src.includes("¬ ModElevenHistory 2 (nineParent k)"));
 ck("scope","source only",I.native_status.new_source_entries===0&&I.native_status.native_compilation_not_run===true);
 ck("scope","other caps not excluded",I.scope.not_claimed.includes("No complete classification of the other forty-four overflow-nine caps."));
 ck("scope","whole family not excluded",I.scope.not_claimed.includes("No exclusion of the entire quiet-gap family."));
 return{schema:"QUIET_NINE_PARENT_TWO_STEP_CHECKS_V1",status:"STATIC_AND_FINITE_PREFIX_CHECKS_ONLY",comparisons:rows.length,topics:[...new Set(rows.map(r=>r.topic))],rows,transition_tests,finite,native_executions:0,python_executions:0,source_identity:I.source.identity,driver_identity:I.driver.identity};
}