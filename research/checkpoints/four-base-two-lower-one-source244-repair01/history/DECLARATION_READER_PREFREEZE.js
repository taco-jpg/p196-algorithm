function check244Repair(ctx,H){
  const rows=[];const check=(id,ok,details={})=>rows.push({id,pass:!!ok,...details});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const occurrences=(s,t)=>s.split(t).length-1;
  const declarations=(text)=>{
    const starts=[...text.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
    return starts.map((m,i)=>{
      const end=i+1<starts.length?starts[i+1].index:text.length;
      const whole=text.slice(m.index,end);
      const marker=m[2]==="theorem"||m[2]==="lemma"?":= by":":=";
      const at=whole.indexOf(marker);
      if(at<0)throw Error("Missing declaration body: "+m[3]);
      return {name:m[3],kind:m[2],visibility:m[1]||"public",header:whole.slice(0,at),body:whole.slice(at),whole};
    });
  };
  for(const [key,expected] of [["original","6c04cdedb7d3da0b90777f196c97627826108d24"],["current","5d3334f308c7cfe1424e5a88f063597bac574d79"],["audit","471c469404e9d3a19ef0bff90d531942cfd51cb3"]])
    check("whole_"+key,H.fingerprint(ctx[key]).git_blob_sha1===expected,{expected});
  const old=declarations(ctx.original),cur=declarations(ctx.current);
  check("all_24_declarations_retained",old.length===24&&cur.length===24&&same(old.map(d=>[d.name,d.kind,d.visibility]),cur.map(d=>[d.name,d.kind,d.visibility])));
  const changed=[];
  for(let i=0;i<old.length;i++){
    check("header_"+old[i].name,old[i].header===cur[i].header);
    if(old[i].body!==cur[i].body)changed.push(old[i].name);
    else check("unchanged_body_"+old[i].name,true);
  }
  check("only_two_private_proof_bodies_changed",same(changed,["low100_high000_forces_one","nine_zero_low_future"]));
  for(const name of changed)check("private_theorem_"+name,cur.find(d=>d.name===name).visibility==="private"&&cur.find(d=>d.name===name).kind==="theorem");
  check("imports_namespace_options_and_prefix_retained",ctx.original.slice(0,ctx.original.indexOf("private theorem row_bit"))===ctx.current.slice(0,ctx.current.indexOf("private theorem row_bit")));
  check("two_exact_delta_groups",ctx.groups.length===2);
  let forward=ctx.original;
  for(let i=0;i<ctx.groups.length;i++){
    const g=ctx.groups[i];
    check("forward_unique_"+i,occurrences(forward,g.before)===1);
    forward=forward.replace(g.before,g.after);
  }
  check("whole_forward_exact",forward===ctx.current);
  let inverse=ctx.current;
  for(let i=ctx.groups.length-1;i>=0;i--){
    const g=ctx.groups[i];
    check("inverse_unique_"+i,occurrences(inverse,g.after)===1);
    inverse=inverse.replace(g.after,g.before);
  }
  check("whole_inverse_exact",inverse===ctx.original);
  const queryLines=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\s/.test(l));
  check("four_source_commands_unchanged",same(queryLines(ctx.original),queryLines(ctx.current))&&queryLines(ctx.current).length===4);
  check("four_full_audit_commands_retained",queryLines(ctx.audit).length===4);
  check("no_new_axioms_or_placeholders",!/\b(?:sorry|admit|axiom|unsafe|partial)\b/.test(ctx.current));
  check("current_byte_delta",H.fingerprint(ctx.current).bytes-H.fingerprint(ctx.original).bytes===424);
  check("exact_redundant_tactic_removal",ctx.groups[0].before.replace("  decide\n","")===ctx.groups[0].after);
  const future=cur.find(d=>d.name==="nine_zero_low_future");
  check("named_x_and_t_equalities_retained",future.body.includes("have xZero : x=0")&&future.body.includes("have tEighteen : t=18"));
  check("ambiguous_subst_and_branch_expansion_removed",!/\bsubst\b/.test(future.body)&&!/\brcases\b/.test(future.body));
  check("exact_high_equalities_composed",future.body.includes("highT.symm.trans tyDiv")&&future.body.includes("highR.symm.trans rzDiv"));
  check("four_explicit_remainder_identities",["Nat.mod_add_div t 10","Nat.mod_add_div (t+y) 10","Nat.mod_add_div r 10","Nat.mod_add_div (r+z) 10"].every(x=>occurrences(future.body,x)===1));
  check("complete_original_eight_conjuncts_returned",future.body.includes("exact ⟨xZero,bOne,cOne,tEighteen,rForm,qForm,tDiv,rDiv⟩"));
  check("prior_peer_bound_to_original_pair",ctx.peer.source.git_blob_sha1===H.fingerprint(ctx.original).git_blob_sha1&&ctx.peer.full_literal_audit.git_blob_sha1===H.fingerprint(ctx.audit).git_blob_sha1);
  check("delta_identity_bindings",ctx.delta.original.git_blob_sha1===H.fingerprint(ctx.original).git_blob_sha1&&ctx.delta.current.git_blob_sha1===H.fingerprint(ctx.current).git_blob_sha1&&ctx.delta.full_unchanged_audit.git_blob_sha1===H.fingerprint(ctx.audit).git_blob_sha1);
  return {schema:"p196-source244-repair01-focused-author-boundary-checks-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_DATA_BOUNDARIES":"FAIL",comparison_count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),declaration_count:old.length,unchanged_headers:old.length,unchanged_other_bodies:old.length-changed.length,changed_private_proofs:changed,rows,checks_scope:"Current exact two-span repair and retained boundaries only; not Lean compilation, full source proof review, or an old suite rerun.",native:0,provider:0,old_source_suites:0};
}
