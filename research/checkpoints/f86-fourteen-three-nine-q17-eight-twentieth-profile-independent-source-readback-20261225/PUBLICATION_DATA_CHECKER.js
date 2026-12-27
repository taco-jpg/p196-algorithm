"use strict";
function verifyQ17ProfileReviewPublication(x,H){
 const checks=[],a=(id,pass)=>checks.push({id,pass:pass===true}),eq=(p,q)=>H.canon(p)===H.canon(q);
 a("raw_commit",x.raw.sha==="0a3e1cf364443d20287de82e69fbec8475d3c1f5"&&x.raw.tree.sha==="973ab9b4a83e348c3a231f4773ea4cb4d45b4286");
 a("sole_parent",eq(x.raw.parents.map(p=>p.sha),["7e34a365d96038bbf8cc1e872f0b019872a005cb"]));
 const leaves=x.packet.tree.filter(r=>r.type==="blob");
 a("whole_packet",!x.packet.truncated&&x.packet.sha==="33bbef1b1a6d0425a26edfd0694fdec509f3b6b3"&&leaves.length===90&&H.buildGitTree(x.rows,H).sha===x.packet.sha);
 for(const r of x.rows){const z=leaves.find(y=>y.path===r.path);a("actual_leaf:"+r.path,!!z&&z.sha===r.git_blob_sha1&&z.size===r.bytes&&z.mode===r.mode);}
 a("all14_new_texts_whole_read",x.whole.length===14&&x.whole.every(r=>r.complete_remote_read===true));
 for(const r of x.whole){const z=x.rows.find(y=>y.path===r.path);a("whole_read:"+r.path,!!z&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===z[k]));}
 a("all76_aliases_explicit",x.aliases.length===76);
 for(const r of x.aliases){const z=x.rows.find(y=>y.path===r.path);a("prior_complete_reuse:"+r.path,!!z&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===z[k]));}
 a("exact90_additions",x.normal.files.length===90&&x.normal.files.every(r=>r.status==="added"&&r.filename.startsWith(x.root+"/"))&&new Set(x.normal.files.map(r=>r.filename)).size===90);
 a("normal_delta_exact_leaf_map",x.normal.files.every(r=>{const z=leaves.find(y=>x.root+"/"+y.path===r.filename);return !!z&&z.sha===r.sha;}));
 a("path_spine_actual",x.spine.length===3&&x.spine[0].sha===x.raw.tree.sha&&x.spine.at(-1).child===x.packet.sha);
 for(let i=0;i<2;i++)a("outside_root:"+i,eq(x.spine[i].tree.filter(r=>r.path!==x.spine[i].selected),x.parent_spine[i].tree.filter(r=>r.path!==x.parent_spine[i].selected)));
 a("outside_root:2",eq(x.spine[2].tree.filter(r=>r.path!==x.spine[2].selected),x.parent_spine[2].tree));
 const failed=checks.filter(r=>!r.pass);return {schema:1,status:failed.length?"FAIL_WHOLE_PUBLICATION_READBACK":"PASS_WHOLE_PUBLICATION_READBACK",check_count:checks.length,failed,checks};
}
