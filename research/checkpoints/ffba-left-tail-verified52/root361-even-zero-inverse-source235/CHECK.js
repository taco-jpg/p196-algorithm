function checkEvenZeroSource(source,driver,parent,model,witness) {
 const rows=[],ck=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const st=(g,l,h,d)=>({overflow:g,low:l,high:h,delay:d,started:true});
 const z0=st(0,0,0,-1),n0=st(0,1,1,-1),z1=st(1,0,0,0);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const zeroRows=[[z0,0,z0],[st(0,0,1,-1),10,st(0,1,0,-1)],[n0,9,n0],[z1,0,z1],[z1,0,st(1,0,1,1)],[st(1,0,1,0),10,st(1,1,0,0)],[st(1,0,1,0),10,st(1,1,1,1)],[st(1,1,0,0),9,st(1,1,0,9)],[st(1,1,1,0),9,st(1,1,1,0)]];
 const good=[[z0,0,z0],[n0,9,n0],[z1,0,z1]];
 let finite=0,previous=0;
 for(const e of zeroRows)for(const odd of [false,true])for(let v=0;v<19;v++){
  const c=odd?v:null,ex=model.extra(e[2],c),premise=model.terminal(e[2],c)&&model.center(e[2],c)===null&&(ex.length===0||(ex.length===1&&ex[0]===0));
  const conclusion=(eq(e,good[0])&&c===null)||(eq(e,good[1])&&c===null)||(eq(e,good[2])&&c===0);
  if(premise&&!conclusion)throw Error("new_terminal_counterexample");finite++;
 }
 for(const e of zeroRows)for(const r of good){if(eq(e[2],r[2])&&!eq(e,r))throw Error("new_previous_counterexample");previous++;}
 ck("new_terminal342",finite===342);ck("new_previous27",previous===27);
 const aliases=source.match(/^use_inverse_stock ([\s\S]*?)\n\ndef n0/m)[1].trim().split(/\s+/);
 for(const name of aliases)ck("accepted_private_name:"+name,new RegExp("^private (?:def|abbrev|theorem) "+name+"(?:[ (:]|$)","m").test(parent));
 ck("exact20_original_name_aliases",aliases.length===20);
 ck("no_parent_proof_bodies_copied",!source.includes("private theorem zero_steps_checked")&&!source.includes("private theorem path_end_shape")&&!source.includes("private theorem ready_pair_path"));
 ck("scope_lookup_only",source.includes("let _ ← Lean.getConstInfo nm")&&source.includes("OpenDecl.explicit id.getId nm :: scope.openDecls")&&!source.includes("addDecl")&&!source.includes("setEnv")&&!source.includes("modifyEnv"));
 const publics=[...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),audits=[...source.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]);
 ck("public_four",publics.length===4&&eq(publics,audits));
 for(const name of publics){ck("full_imported_type:"+name,driver.includes("def api_"+name+" :"));ck("imported_audit:"+name,driver.includes("#print axioms api_"+name));ck("original_binding:"+name,driver.includes("@P196.OriginalCountObserver.EvenZeroStockInverse."+name));}
 ck("no_prohibited_construct",!new RegExp("\\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\\b").test(source));
 ck("at_least_two_output_zeros",source.includes("List.replicate (k+2) 0"));
 ck("growth_consumes_exact_one_zero",source.includes("p = ⟨front ++ List.replicate (k+1) 0,some 0⟩"));
 ck("terminal_extra_preserved",source.includes("List.append_inj' hys")&&source.includes("terminalExtra t p.center = some 0"));
 for(const [xs,ys,g,steps]of [[witness.source,witness.middle,0,witness.source_states],[witness.middle,witness.target,1,witness.middle_states]]){
  let s=model.init(g);for(let i=0;i<xs.length;i++){const t=steps[i];ck("actual_witness_edge:"+g+":"+i,model.trans(s,xs[i],t.high)&&eq(model.next(s,xs[i],t.high),t)&&model.emit(s,xs[i],t.high)===ys[i]);s=t;}
 }
 for(let k=0;k<20;k++){const p={pairs:witness.source.concat(Array(k).fill(9)),center:null},r={pairs:witness.middle.concat(Array(k).fill(0)),center:null},f={pairs:witness.target.concat(Array(k).fill(0)),center:0};ck("actual_word_regression:"+k,model.ready(p)&&!model.bad(p)&&model.key(model.step(p))===model.key(r)&&model.key(model.step(r))===model.key(f));}
 return{schema:"P196_EVEN_ZERO_INVERSE_AUTHOR_CHECKS_V1",checks:rows.length,failures:0,new_terminal_cases:finite,new_previous_cases:previous,reused_original_private_declarations:aliases,native_invocations:0,rows};
}
