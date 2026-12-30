function review244Repair01(inputs, H) {
  const rows = [];
  function check(label, pass, detail) { rows.push({label, pass:!!pass, detail}); }
  function samePin(a,b) { return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]); }
  function occurrences(text, part) { return part ? text.split(part).length-1 : 0; }
  function declarations(text) {
    const re=/^(?:(private)\s+)?(theorem|def|lemma)\s+([A-Za-z0-9_'.]+)/gm;
    const found=[...text.matchAll(re)];
    return found.map((m,i)=>{
      const start=m.index,end=i+1<found.length?found[i+1].index:text.length,block=text.slice(start,end),split=block.indexOf(":=");
      if(split<0) throw new Error("Missing declaration delimiter "+m[3]);
      return {name:m[3],private:!!m[1],kind:m[2],start,end,header:block.slice(0,split),block};
    });
  }
  const old=inputs.oldSource,cur=inputs.currentSource,audit=inputs.audit,delta=inputs.delta;
  const op=H.fingerprint(old),cp=H.fingerprint(cur),ap=H.fingerprint(audit);
  check("exact rejected source",op.git_blob_sha1==="6c04cdedb7d3da0b90777f196c97627826108d24"&&op.bytes===18356&&op.sha256==="f755210050d6f19d589eeea3cfd1febd62e7b6113c18e65efa8ee4f74ce3f21f",op);
  check("exact current source",cp.git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79"&&cp.bytes===18780&&cp.sha256==="50c9e6324db31c8e5beee2f7ce7e0cf6f13fe18d095f16c88f7a7815d6ee20bc",cp);
  check("exact complete retained audit",ap.git_blob_sha1==="471c469404e9d3a19ef0bff90d531942cfd51cb3"&&ap.bytes===35825&&ap.sha256==="9f8b50a45c39fdc30abffa3ffc83f22ad03a3ee106ed34f5166db5471fb9a668",ap);
  check("delta original pin",samePin(delta.original,op));
  check("delta current pin",samePin(delta.current,cp));
  check("delta full audit pin",samePin(delta.full_unchanged_audit,ap));
  check("exactly two delta groups",delta.groups.length===2&&delta.group_count===2);
  check("exact byte difference",cp.bytes-op.bytes===424,{difference:cp.bytes-op.bytes});
  let forward=old;
  for(const [i,g] of delta.groups.entries()) {
    check("unique forward group "+i,occurrences(forward,g.before)===1&&g.occurrences===1,{declaration:g.declaration});
    forward=forward.replace(g.before,g.after);
    check("unique inverse replacement "+i,occurrences(forward,g.after)===1);
  }
  check("whole source forward inverse authority",forward===cur);
  let reverse=cur;
  for(const [i,g] of [...delta.groups].reverse().entries()) {
    check("unique reverse group "+i,occurrences(reverse,g.after)===1);
    reverse=reverse.replace(g.after,g.before);
  }
  check("whole rejected source recovered",reverse===old);
  const od=declarations(old),nd=declarations(cur),changed=[];
  check("existing 24 declarations only",od.length===24&&nd.length===24);
  check("names kinds privacy and order unchanged",JSON.stringify(od.map(x=>[x.name,x.kind,x.private]))===JSON.stringify(nd.map(x=>[x.name,x.kind,x.private])));
  for(let i=0;i<od.length;i++) {
    check("unchanged complete header "+od[i].name,od[i].header===nd[i].header,{header:H.fingerprint(nd[i].header)});
    if(od[i].block!==nd[i].block) changed.push(od[i].name);
    else check("unchanged complete declaration "+od[i].name,od[i].block===nd[i].block,{body:H.fingerprint(nd[i].block)});
  }
  check("only the two measured private bodies changed",JSON.stringify(changed)===JSON.stringify(["low100_high000_forces_one","nine_zero_low_future"]));
  check("changed declarations remain private theorems",nd.filter(x=>changed.includes(x.name)).every(x=>x.private&&x.kind==="theorem"));
  check("source prefix imports options namespaces unchanged",old.slice(0,od[0].start)===cur.slice(0,nd[0].start));
  const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
  check("source query stream unchanged four commands",commands(cur).length===4&&JSON.stringify(commands(cur))===JSON.stringify(commands(old)),commands(cur));
  check("audit stream retains four commands",commands(audit).length===4,commands(audit));
  check("audit exact retained whole bytes",audit===inputs.originalAudit);
  check("complete two public theorem bodies unchanged",nd.filter(x=>!x.private&&x.kind==="theorem").length===2&&nd.filter(x=>!x.private&&x.kind==="theorem").every(x=>od.find(y=>y.name===x.name).block===x.block));
  check("three public definitions unchanged",nd.filter(x=>!x.private&&x.kind==="def").length===3&&nd.filter(x=>!x.private&&x.kind==="def").every(x=>od.find(y=>y.name===x.name).block===x.block));
  check("first change removes only terminal decide",delta.groups[0].after===delta.groups[0].before.replace("  decide\n",""));
  const proof=nd.find(x=>x.name==="nine_zero_low_future").block;
  check("existing xZero and tEighteen prefix retained",proof.includes("  have xZero : x=0 := by omega\n  have tEighteen : t=18 := by\n    simpa only [xZero,Nat.reduceAdd,Nat.reduceMod] using tRow\n"));
  check("four correctly indexed remainder identities",["Nat.mod_add_div t 10","Nat.mod_add_div (t+y) 10","Nat.mod_add_div r 10","Nat.mod_add_div (r+z) 10"].every(x=>occurrences(proof,x)===1));
  check("quotient equalities explicitly named",["have tDiv : t/10=1","have tyDiv : (t+y)/10=1","have rDiv : r/10=1","have rzDiv : (r+z)/10=1"].every(x=>occurrences(proof,x)===1));
  check("quotient-to-bit equality orientation",proof.includes("have bOne : b=1 := highT.symm.trans tyDiv")&&proof.includes("have cOne : c=1 := highR.symm.trans rzDiv"));
  check("original eight result fields returned in order",proof.includes("exact ⟨xZero,bOne,cOne,tEighteen,rForm,qForm,tDiv,rDiv⟩"));
  check("replacement no subst or case split",!/\b(?:subst|rcases)\b/.test(delta.groups[1].after));
  check("replacement introduces no axiom sorry admission or option",!/\b(?:axiom|sorry|admit|unsafe|set_option)\b/.test(delta.groups.map(x=>x.after).join("\n")));
  check("author 11 current members and 12 bounded origins",inputs.carrier.members.length===11&&inputs.index.members.length===12);
  check("unique bounded paths",new Set(inputs.index.members.map(x=>x.path)).size===12);
  for(const m of inputs.index.members) {
    const body=inputs.bodies[m.path];
    check("whole origin "+m.path,typeof body==="string"&&samePin(H.fingerprint(body),m),{git_blob_sha1:m.git_blob_sha1});
  }
  check("carrier source equals independently held source",inputs.bodies["source/OneEightLow111FourBaseTwoLowerOne.lean.txt"]===cur);
  check("carrier audit equals independently held full audit",inputs.bodies["source/OneEightLow111FourBaseTwoLowerOneAudit.lean.txt"]===audit);
  check("carrier rejected source equals independently held preimage",inputs.bodies["history/REJECTED_OneEightLow111FourBaseTwoLowerOne.lean.txt"]===old);
  check("prior genuine peer exact",H.fingerprint(inputs.priorPeerText).git_blob_sha1==="5ecd35d340448ef5833aca45c4986edd2446b8f2");
  check("author source audit and inverse match current handoff",samePin(inputs.descriptor.source,cp)&&samePin(inputs.descriptor.full_unchanged_audit,ap)&&inputs.descriptor.exact_two_block_inverse.git_blob_sha1==="ce2e7ecfcdc12bcf49eb616df207397da5339ab4");
  const o=inputs.observation;
  check("observed failed run scope",o.head==="7a3550d4ca549c018d5f162eeaddb5f0c898c7e9"&&o.run_id===52645162643&&o.job_id===162916464604&&o.source===op.git_blob_sha1&&o.audit===ap.git_blob_sha1);
  check("observed source failure no admission",o.returncode===1&&o.admission===false&&o.replay==="UNRUN"&&o.full_audit==="UNRUN");
  check("raw log honestly unavailable",o.raw_log_bytes===3344&&o.whole_raw_log_held_here===false&&inputs.readback.raw_original_compiler_log_fetched===false);
  check("leaf cost retained as leaf",o.compile_seconds==="4.718312296"&&o.whole_cost==="UNKNOWN_PENDING_ROOT_ORIGINAL_ARTIFACT_RECOVERY");
  check("author observer history preserved",Array.isArray(inputs.authorMain.observer_history)&&inputs.authorMain.observer_history.length===2&&inputs.bodies["history/AUTHOR_OBSERVER_HISTORY.json"]!==undefined);
  check("author old suite and native not rerun",inputs.authorMain.old_suite_execution===0&&inputs.authorMain.native_execution===0&&inputs.authorMain.provider_execution===0&&inputs.authorMain.ref_mutations===0);
  return {
    schema:"p196-source244-repair01-independent-current-comparisons-v1",
    status:rows.every(x=>x.pass)?"PASS_CURRENT_STATIC_COMPARISONS":"FAIL_CURRENT_STATIC_COMPARISONS",
    total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,
    source:cp,rejected_source:op,full_unchanged_audit:ap,
    declaration_count:nd.length,unchanged_headers:24,unchanged_other_bodies:22,
    changed_private_declarations:changed,checks:rows,
    comparison_scope:"Current exact two-block delta, preservation and bounded custody only; no old source or author suite.",
    native_execution:0,provider_execution:0,old_suite_execution:0,raw_original_log_claim:false
  };
}