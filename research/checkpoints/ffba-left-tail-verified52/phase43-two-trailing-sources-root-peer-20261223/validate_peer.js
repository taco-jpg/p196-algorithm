function validateTrailingPeer(i,h,decl){
 const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},s=i.source,b=i.binding.publication;
 ck("exact current subject",h.sha256(s)==="1b584bb525b8ef7834edbeecf9c99ff9121785eaa3e6d51866e80cc7b47e0bb4"&&h.utf8(s).length===5559);
 ck("accepted607 fixed",i.core.accepted_count===607&&h.sha256(i.files["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("actual author commit tree",i.git_commit.sha===b.commit&&i.git_commit.tree.sha===b.tree);
 ck("sole exact parent",i.git_commit.parents.length===1&&i.git_commit.parents[0].sha===b.sole_parent);
 ck("all and only author paths",JSON.stringify(i.changed_paths.slice().sort())===JSON.stringify(i.binding.rows.map(r=>r.repository_path).sort()));
 ck("80 full current files",i.binding.rows.length===80&&Object.keys(i.files).length===80);
 for(const r of i.binding.rows)ck(r.path+":complete readback",h.sha256(i.files[r.path])===r.sha256&&h.utf8(i.files[r.path]).length===r.bytes);
 ck("1055480 current bytes",Object.values(i.files).reduce((n,t)=>n+h.utf8(t).length,0)===1055480);
 ck("no proof escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
 ck("fixed source options",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option Elab.async false")&&s.includes("set_option autoImplicit false"));
 const imports=t=>[...t.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
 ck("exact imports",JSON.stringify(imports(s))===JSON.stringify(i.deps.direct_imports));
 const pending={};let ac=0,pe=0;
 for(const d of i.deps.suppliers){
  const t=i.files[d.path],a=i.core.pairs.find(x=>x.module===d.module);
  ck(d.module+":complete supplier",h.sha256(t)===d.sha256&&h.utf8(t).length===d.bytes);
  ck(d.module+":literal imports",JSON.stringify(imports(t))===JSON.stringify(d.imports));
  if(d.accepted_tuple){ac++;ck(d.module+":exact607 tuple",JSON.stringify(a)===JSON.stringify(d.accepted_tuple));ck(d.module+":accepted source",a.source_sha256===d.sha256);}
  else{pe++;pending[d.module]=t;ck(d.module+":not accepted",!a);if(d.independent_peer)ck(d.module+":full adopted peer",h.sha256(i.files[d.independent_peer.path])===d.independent_peer.sha256);else ck(d.module+":exact late91342 adoption",d.sha256==="91342c023701369034460eb0274bf02f1992f012c4ba4672b7f874efeaf3c49f"&&i.adoption.source_sha256===d.sha256&&h.sha256(i.files["late_peer_adoption/full_cap_review.json"])==="1e6a8f8f6f2f1b61852be755821cb302e8c5dec7318444ddcb6e9b0ab752b697");}
 }
 ck("18accepted15pending33full",ac===18&&pe===15&&i.deps.suppliers.length===33);
 const seen=new Set(),todo=imports(s);let reachable=0;
 while(todo.length){const m=todo.pop();if(seen.has(m)||!m.startsWith("P196."))continue;seen.add(m);if(pending[m])todo.push(...imports(pending[m]));else{const a=i.core.pairs.find(x=>x.module===m);ck(m+":reachable accepted",!!a);reachable++;todo.push(...a.imports);}}
 ck("279accepted reachable",reachable===279);
 ck("16 full contracts",i.apis.length===16);
 for(const a of i.apis){const d=i.deps.suppliers.find(x=>x.module===a.module);ck(a.name+":full contract",decl(i.files[d.path],a.name,a.kind)===a.full_text);ck(a.name+":exact source binding",a.source_sha256===d.sha256&&a.source_git_blob===d.git_blob&&a.source_bytes===d.bytes);ck(a.name+":reachable",seen.has(a.module));}
 ck("three full bodies",i.headers.length===3&&[...s.matchAll(/^(?:private )?theorem /gm)].length===3);
 for(const a of i.headers)ck(a.name+":exact full header",decl(s,a.name.split(".").pop())===a.full_text);
 ck("one full definition",i.defs.length===1&&decl(s,i.defs[0].name,"definition")===i.defs[0].full_text);
 ck("three exact audit requests",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(i.headers.map(x=>x.name.split(".").pop())));
 ck("whole old words retained",s.includes("TwoSameJWords Q ∧ TwoTrailingTrace Q")&&s.includes("have hkeep := hwords")&&s.includes("exact ⟨hkeep,hcut50,hcut52,p,R,X,J,Y,S,"));
 ck("actual p retained",s.includes("p=exitCarry J.reverse 1 ∧ p≤1")&&s.includes("rw [← hpdef] at hh"));
 ck("actual leading9 inlet0",s.includes("have hDf : exitCarry (9::R) 0=0")&&s.includes("using hRf"));
 ck("actual leading15 inlet1",s.includes("have hJ0f : exitCarry (15::J) 0=1")&&s.includes("using hJf"));
 ck("correct X whole alignment",s.includes("using aligned_cons 9 R 0 0")&&s.includes("simpa only [hRr"));
 ck("correct Y whole alignment",s.includes("have hh := aligned_cons 15 J 0 1")&&s.includes("(15+p)%10=5+p")&&s.includes("5+(5+p)=10+p"));
 ck("same complete phase50 raw arguments",s.includes("(9::R) (18::X) (15::J) hD hX0 hDf hX0word hmap50"));
 ck("same complete phase52 raw arguments",s.includes("(15::J) ((10+p)::Y) ((7+p)::S) hJ0 hY0 hJ0f hY0word hmap52"));
 ck("literal Q tail transports",s.includes("[h49,h50,List.tail_cons] using hraw50.2.2.2")&&s.includes("[h51,h52,List.tail_cons] using hraw52.2.2.2"));
 ck("whole raw records retained",s.includes("h49,h50,h51,h52,h53,hpdef,hp,hraw50,hraw52⟩"));
 ck("whole K2 trace retained",s.includes("TwoSameJTrace Q ∧ TwoTrailingTrace Q")&&s.includes("exact ⟨hprior,hnew.2⟩"));
 ck("original terminal2 second9 retained",s.includes("(hrow12 : Q 12=P++[2])")&&s.includes("(h9 : (Q 33).tail.headD 0=9)")&&s.includes("exact ⟨hprior.1,hprior.2,hnew.2⟩"));
 ck("no physical K3 supplier used",!/returning_phase43_three|returning_phase12_two_second9_three/.test(s));
 ck("no empty or scalar assumptions added",!/\(h\w* : (?:R|X|J|Y|S)≠\[\]\)/.test(s));
 ck("current91342 full peer is exact",i.adoption.review.commit==="a4e574216e4f68b3864e4f5897f4565e1514afad"&&i.adoption.review.sha256==="1e6a8f8f6f2f1b61852be755821cb302e8c5dec7318444ddcb6e9b0ab752b697");
 return {status:"PASS_INDEPENDENT_SOURCE_DATA_ONLY",summary:{total:checks.length,passed:checks.length,failed:0},reachable_accepted:reachable,checks,compiler_calls:0,checker_calls:0,source_execution:0,object_reads:0,scalar_enumeration_calls:0};
}
