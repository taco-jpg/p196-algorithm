function validateMembershipRepair(i,H,E){
 const checks=[]; const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("exact old source",H.sha256(i.old)==="fcf0223ffbedee2ff13a526750386060cb1d6c30c404cbdcf06fdafb9aff4728"&&H.utf8(i.old).length===7928);
 check("exact new source",H.sha256(i.current)===i.delta.new_source.sha256&&H.gitBlobOfText(i.current)===i.delta.new_source.git_blob&&H.utf8(i.current).length===7874);
 let forward=i.old;for(const [n,r]of i.delta.replacements.entries()){check("unique old fragment "+n,forward.split(r.from).length===2);forward=forward.replace(r.from,r.to);}
 check("exact whole forward",forward===i.current);
 let inverse=i.current;for(const [n,r]of i.delta.replacements.slice().reverse().entries()){check("unique new fragment "+n,inverse.split(r.to).length===2);inverse=inverse.replace(r.to,r.from);}
 check("exact whole inverse",inverse===i.old);
 const a=H.inspectLeanSource(i.old),b=H.inspectLeanSource(i.current);
 check("four declaration names unchanged",eq(Object.keys(a.declarations),Object.keys(b.declarations))&&Object.keys(b.declarations).length===4);
 for(const x of i.delta.full_headers){const n=x.name.split(".").pop();check("unchanged complete header "+n,E(i.old,n,"header")===x.header&&E(i.current,n,"header")===x.header&&H.sha256(x.header)===x.sha256);}
 check("HeadRows definition unchanged",E(i.old,"HeadRows","body")===E(i.current,"HeadRows","body"));
 check("ordered imports unchanged",eq(a.imports,b.imports)&&b.imports.length===3);
 check("three audits unchanged",eq(a.audits,b.audits)&&b.audits.length===3);
 check("full standard source pinned",H.sha256(i.standard)===i.delta.new_standard_contract.source_sha256&&H.gitBlobOfText(i.standard)===i.delta.new_standard_contract.source_git_blob&&H.utf8(i.standard).length===148264);
 check("complete mem_cons_self declaration",i.standard.includes(i.delta.new_standard_contract.complete_text)&&H.sha256(i.delta.new_standard_contract.complete_text)===i.delta.new_standard_contract.sha256);
 check("a-cons membership",i.current.includes("have ha : a≤18 := hG a List.mem_cons_self"));
 check("b-cons membership",i.current.includes("have hb : b≤18 := hW b (by\n      rw [hshape]\n      exact List.mem_cons_self)"));
 check("W cons equation retained",i.current.includes("have hshape : W=b::B := by"));

 check("prior complete peer hash",H.sha256(i.prior)===i.delta.prior_full_peer.report_sha256&&H.gitBlobOfText(i.prior)===i.delta.prior_full_peer.report_git_blob);
 check("prior204 review adopted",JSON.parse(i.prior).validation.independent_data_checks===204);
 check("original failed source exact",i.failure.source.source_sha256===H.sha256(i.old));
 check("original compile failed",i.failure.compile.exit_code===1&&i.failure.status==="COMPILE_FAILED_CHECKER_UNSTARTED_NO_ACCEPTANCE");
 check("original checker unstarted",i.failure.checks.some(x=>x.id==="checker_not_started"&&x.pass));
 check("original source unaccepted",i.failure.raw_or_physical_acceptance===false&&i.failure.accepted_count_unchanged===614);
 check("saved console exact",H.sha256(i.console)===i.failure.console.sha256&&H.gitBlobOfText(i.console)===i.failure.console.git_blob&&H.utf8(i.console).length===i.failure.console.bytes);
 check("two observed errors",(i.console.match(/: error: application type mismatch/g)||[]).length===2&&i.console.includes(":112:71: error:")&&i.console.includes(":116:19: error:"));
 check("equality versus True diagnostic",i.console.includes("Or.inl rfl")&&i.console.includes("True : Prop"));
 check("all author paths added",i.commit.files.length===12&&i.commit.files.every(f=>f.status==="added"));
 for(const f of i.commit.files){const text=i.files[f.filename];check("full current author path "+f.filename,typeof text==="string"&&H.gitBlobOfText(text)===f.sha);}
 for(const f of i.manifest.files){const text=i.files[i.prefix+"/"+f.path];check("manifest bytes/hash "+f.path,H.sha256(text)===f.sha256&&H.gitBlobOfText(text)===f.git_blob&&H.utf8(text).length===f.bytes);}
 check("no new native claimed",i.delta.native_status==="REPAIRED_SOURCE_UNEXECUTED"&&i.delta.compiler_calls===0&&i.delta.checker_calls===0);
 return {status:"PASS_INDEPENDENT_TWO_FRAGMENT_SOURCE_API_DELTA",check_count:checks.length,checks,native_calls:0,original_endpoint_calls:0};
}
