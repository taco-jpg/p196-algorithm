function reviewSavedSixFinal(input,r,U,G){
 const checks=r.checks,ck=(name,pass)=>checks.push({name,pass:!!pass}),pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},R=input.peer_input.records,d=JSON.parse(R["FINAL_BINDING_DELTA.json"].content);
 const core=input.peer_input.core,binding=input.peer_input.binding,final=input.peer_input.final;
 ck("actual binding sole core parent",input.binding_commit.sha===binding&&input.binding_commit.parents.length===1&&input.binding_commit.parents[0].sha===core);
 ck("actual final sole binding parent",input.final_commit.sha===final&&input.final_commit.parents.length===1&&input.final_commit.parents[0].sha===binding);
 ck("five actual documentary paths",input.binding_delta.changes.length===5&&JSON.stringify(input.binding_delta.changes.map(x=>x.path).sort())===JSON.stringify([...d.expected_core_to_binding_paths].sort()));
 ck("three whole frames thirteen leaves",d.frames.length===3&&d.changed_json_leaves===13&&d.frames.reduce((s,f)=>s+f.changes.length,0)===13);
 for(const f of d.frames){const name=f.path.slice(input.prefix.length+1),a=JSON.parse(f.before),b=JSON.parse(f.after);
   ck("complete frame before "+name,R["core/"+name].content===f.before);ck("complete frame after "+name,R[name].content===f.after);
   for(const k of ["bytes","sha256","git_blob"]){ck("frame before pin "+name+" "+k,pin(f.before)[k]===f.before_pin[k]);ck("frame after pin "+name+" "+k,pin(f.after)[k]===f.after_pin[k]);}
   for(const x of f.changes){let av=a,bv=b;for(const p of x.path.slice(0,-1)){av=av[p];bv=bv[p];}const leaf=x.path.at(-1);ck("only null to actual core "+name+" "+x.path.join("."),av[leaf]===null&&bv[leaf]===core&&x.before===null&&x.after===core);av[leaf]=core;bv[leaf]=null;}
   ck("exact full documentary inverse "+name,JSON.stringify(a,null,2)+"\n"===f.after&&JSON.stringify(b,null,2)+"\n"===f.before);
   const actual=input.binding_delta.changes.find(x=>x.path===f.path);ck("frame actual Git before after "+name,actual.old.sha===f.before_pin.git_blob&&actual.current.sha===f.after_pin.git_blob);
 }
 const receipt=R["PUBLICATION_READBACK.json"],change=input.final_delta.changes[0];
 ck("sole final receipt path",input.final_delta.changes.length===1&&change.old===null&&change.path===input.prefix+"/PUBLICATION_READBACK.json");
 ck("full final receipt exact Git",pin(receipt.content).git_blob===change.current.sha);
 const p=JSON.parse(receipt.content);ck("author exact84 versions",p.core_complete_readbacks.length===78&&p.binding_complete_readbacks.length===5&&p.complete_file_versions_before_receipt===83);
 ck("final readiness remains false",p.all_restore_readiness_false===true&&p.current_intake_report===null&&p.root_control_review===null&&p.independent_control_review===null&&p.current_intake_invocations===0&&p.binary_reads===0);
 r.checks_passed=checks.filter(c=>c.pass).length;r.checks_failed=checks.filter(c=>!c.pass).length;r.blockers=checks.filter(c=>!c.pass).map(c=>c.name);r.status=r.checks_failed?"FAILED":"PASS";r.documentary_binding_verified={frames:3,leaves:13,paths:5,final_receipt_only:true,source_files_changed:0};return r;
}