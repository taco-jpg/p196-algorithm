function verify235Correction(files,H) {
 const rows=[],add=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const old=files["history/initial_packet/source/OneEightLow111ThirteenEightSuccessor.lean"],cur=files["source/OneEightLow111ThirteenEightSuccessor.lean"],audit=files["source/OneEightLow111ThirteenEightSuccessorAudit.lean"];
 const d=JSON.parse(files["ONE_LINE_CORRECTION.json"]);
 const U=(0,eval)(files["history/initial_packet/tools/TYPE_UTILITIES.js"]+"\n({decls,telescope})");
 add("old-source-whole-pin",H.fingerprint(old).git_blob_sha1==="2205e38a553c9b973eb4207fe7add833e5f2184f",H.fingerprint(old));
 add("current-source-whole-pin",H.fingerprint(cur).git_blob_sha1==="9ed7758d16372193e1433040883fc7d42baf5430",H.fingerprint(cur));
 add("audit-whole-pin",H.fingerprint(audit).git_blob_sha1==="a2b7b0391832f10986af4bba4b9e3480640ead01",H.fingerprint(audit));
 add("old-site-unique",old.split(d.group.before).length===2,d.group.before);
 add("new-site-unique",cur.split(d.group.after).length===2,d.group.after);
 add("whole-forward",old.replace(d.group.before,d.group.after)===cur,"only one existing supplier application");
 add("whole-inverse",cur.replace(d.group.after,d.group.before)===old,"original complete source unchanged");
 add("audit-byte-exact",audit===files["history/initial_packet/source/OneEightLow111ThirteenEightSuccessorAudit.lean"],"complete full17/17 audit");
 const a=U.decls(old),b=U.decls(cur);
 add("same-declaration-names",H.canon(a.map(x=>[x.name,x.kind,x.private]))===H.canon(b.map(x=>[x.name,x.kind,x.private])),"all22 declarations");
 for(const x of a){const y=b.find(t=>t.name===x.name);add("same-header:"+x.name,x.header===y.header,"complete source interface");
   if(x.name!=="same_matched_six_eight_low011_successor")add("same-body:"+x.name,x.body===y.body,"unaffected declaration byte-exact");}
 const changed=b.find(x=>x.name==="same_matched_six_eight_low011_successor");
 add("typed-T-admissibility",changed.body.includes("change Admissible L T at hT")&&changed.body.includes("change carry T L=0 at hcT")&&changed.body.includes("have step := row_ng T L i hT iL hcT"),"existing T row uses existing T hypotheses");
 add("no-old-wrong-site",!cur.includes("row_ng T L i hR iL hcR"),"Root concrete error removed");
 add("public17-17",b.filter(x=>x.kind==="theorem"&&!x.private).every(x=>U.telescope(x.header).args.length===17),"unchanged original caller counts");
 add("source-query-order",cur.slice(cur.indexOf("\n#check "))===old.slice(old.indexOf("\n#check ")),"same4 source queries");
 const manifest=JSON.parse(files["history/INITIAL_MANIFEST.json"]);
 for(const r of manifest.files)add("preserved-initial:"+r.path,H.canon(H.fingerprint(files["history/initial_packet/"+r.path]))===H.canon({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}),"original whole body retained");
 return {schema:"p196-source235-current-correction-data-v1",status:rows.every(x=>x.pass)?"PASS_NARROW_SOURCE_CORRECTION":"FAILED",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,old185_suite:0,native:0,provider:0,source_statements_changed:0,audit_changed:false};
}
