(function(H) {
  return async function publishBundleFast(spec, manifest, packet, journalPath, knownBlobs=[]) {
    const known=new Set(knownBlobs);
    const journal={schema:'p196-journaled-text-publication-v1',spec,files:manifest,steps:[]};
    let initialized=false, savedSteps=0;
    async function persist() {
      if(!initialized) {
        await H.saveJson(journalPath,journal);
        initialized=true;savedSteps=journal.steps.length;return;
      }
      const delta={expected_steps:savedSteps,steps:journal.steps.slice(savedSteps)};
      if(journal.tree)delta.tree=journal.tree;
      if(journal.result)delta.result=journal.result;
      const cmd="python - <<'PY'\nimport json,pathlib,os\np=pathlib.Path("+JSON.stringify(journalPath)+")\nd=json.loads("+JSON.stringify(JSON.stringify(delta))+")\nj=json.loads(p.read_text())\nassert len(j['steps'])==d['expected_steps']\nj['steps'].extend(d['steps'])\nfor k in ['tree','result']:\n if k in d:j[k]=d[k]\nt=p.with_name(p.name+'.writing')\nt.write_text(json.dumps(j,indent=2)+'\\n')\nos.replace(t,p)\nPY";
      const r=await H.shell({cmd,max_output_tokens:800});
      if(r.exit_code!==0)throw new Error("Publication journal persistence failed: "+r.output);
      savedSteps=journal.steps.length;
    }
    await persist();
    for(const [path,f] of Object.entries(manifest)) {
      if(known.has(f.git_blob_sha1))continue;
      const body=await H.readText(packet+'/'+path,f.bytes);
      const r=H.unwrap(await tools.mcp__codex_apps__github_create_blob({repository_full_name:H.repository,content:body,encoding:'utf-8'}));
      if(r.sha!==f.git_blob_sha1)throw new Error('Blob creation mismatch '+path);
      known.add(r.sha);journal.steps.push({operation:'create_blob',path,sha:r.sha});await persist();
    }
    const t=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:H.repository,base_tree_sha:spec.base_tree,tree_elements:Object.entries(manifest).map(([path,f])=>({path:spec.root+'/'+path,mode:f.mode,type:'blob',sha:f.git_blob_sha1}))}));
    if(!t.sha)throw new Error('Tree creation failed');
    journal.tree=t.sha;journal.steps.push({operation:'create_tree',sha:t.sha});await persist();
    const c=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:H.repository,message:spec.message,parent_sha:spec.parent,additional_parent_shas:spec.additional_parents||[],tree_sha:t.sha}));
    if(!c.sha)throw new Error('Commit creation failed');
    const result={...spec,commit:c.sha,tree:t.sha};
    journal.result=result;journal.steps.push({operation:'create_commit',sha:c.sha});await persist();
    return result;
  };
})