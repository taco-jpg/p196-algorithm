return function review(input,author,bodies,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),sig=p=>[p.bytes,p.sha256,p.git_blob].join(":");
 function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
 const data=JSON.parse(author.selected.bindings.content),source=author.selected.helper.content,tests=author.selected.tests.content;
 for(const [k,x]of Object.entries(author.selected))check("selected "+k+" exact bytes",sig(H.pin(x.content))===sig(x.pin));
 const c=input.independent_chain;
 check("immutable commit/root",c.commit.sha===input.observed_commit&&c.commit.tree.sha===c.root.sha);
 check("root/research",c.root.tree.some(x=>x.path==="research"&&x.sha===c.research.sha));
 check("research/checkpoints",c.research.tree.some(x=>x.path==="checkpoints"&&x.sha===c.checkpoints.sha));
 const entries=new Map();
 for(const t of input.independent_subtrees){check(t.path+" immutable tree",!t.value.truncated&&c.checkpoints.tree.some(x=>x.path===t.path.split("/").pop()&&x.sha===t.value.sha));for(const e of t.value.tree)entries.set(t.path+"/"+e.path,e);}
 for(const r of input.original_body_refs){const body=bodies[r.git_blob];check(r.git_blob+" whole raw bytes",typeof body==="string"&&sig(H.pin(body))===sig(r));}
 check("finite63/25/69 inventory",Object.keys(data.bindings).length===63&&Object.keys(data.profiles).length===25&&Object.keys(data.retained_sources).length===69);
 for(const [path,b]of Object.entries(data.bindings)){const e=entries.get(path),p=data.profiles[b.git_blob];check(path+" exact immutable path",!!e&&e.type==="blob"&&e.sha===b.git_blob&&e.mode===b.mode&&e.size===p.bytes);}
 let kinds={},joins=0;
 function imports(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;}else if(s[i++]==='"')break;}}else out+=s[i++];}return [...out.matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));}
 for(const [sha,profile]of Object.entries(data.profiles)){
  const v=JSON.parse(bodies[sha]);kinds[profile.kind]=(kinds[profile.kind]||0)+1;check(sha+" exact schema/status",v.schema===profile.schema&&(profile.status===undefined||v.status===profile.status));
  if(profile.kind==="native"||profile.kind==="source"){
   const ss=v.subjects;check(sha+" unique subjects",new Set(ss.map(x=>x.module)).size===ss.length);
   if(profile.kind==="native"){const pm=new Set(v.providers.map(x=>x.module)),seen=new Set(pm);let closed=pm.size===v.providers.length&&ss.length===profile.subject_count&&v.providers.length===profile.provider_count;
    for(const x of v.providers)closed=closed&&x.imports.every(y=>!y.startsWith("P196.")||pm.has(y));
    for(const x of ss){closed=closed&&!seen.has(x.module)&&x.imports.every(y=>!y.startsWith("P196.")||seen.has(y));seen.add(x.module);}
    check(sha+" provider/subject closed order",closed);check(sha+" original scope limits/order",same(v.limits,profile.limits)&&same(v.execution_order,profile.execution_order)&&v.status===profile.status);}
   for(const x of ss){const kept=data.retained_sources[x.source.git_blob];if(kept){const e=entries.get(kept.path);check(x.module+" retained source/import join "+sha,sig(kept)===sig(x.source)&&e?.sha===kept.git_blob&&e.mode===kept.mode&&e.size===kept.bytes&&same(imports(bodies[kept.git_blob]),x.imports));joins++;}}
  }else if(profile.kind==="preparation"){
   check(sha+" preparation fields",same(Object.keys(v),profile.fields));
   let valid=true,empty=0;for(const x of Object.values(v)){if(Array.isArray(x)){valid=valid&&new Set(x.map(p=>p.git_blob)).size===x.length;for(const pin of x)if(pin.bytes===0){empty++;valid=valid&&pin.sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&pin.git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391";}}}
   check(sha+" canonical retained empty references",valid&&empty>0);
  }else if(profile.kind==="publication"){
   const index=JSON.parse(author.originals.publication_index.content),scope=data.publication;
   check("original publication full index pin",sig(H.pin(author.originals.publication_index.content))===sig(scope.index));
   check("239/882/1112 original partition",v.published_files.length===239&&v.zip_only_files.length===882&&index.original_file_count===1112);
   for(const r of v.published_files){const e=entries.get(v.evidence_root+"/"+r.path);check(r.path+" published exact Git entry",e?.sha===r.git_blob&&e.mode===r.git_mode&&e.size===r.bytes&&r.published_git_blob===r.git_blob);}
   const all=[...v.published_files,...v.zip_only_files],mapped=new Map(index.files.map(r=>[r.path,r]));
   check("complete unique original member index",new Set(all.map(x=>x.path)).size===all.length&&all.filter(x=>x.path!=="FILE_INDEX.json").every(r=>{const clone={...r};delete clone.published_git_blob;return same(clone,mapped.get(r.path));})&&mapped.size===1120);
   check("publication no fresh source adoption",v.source_dispositions==="NOT_ASSESSED"&&v.compiler_or_provider_invocations===0&&v.git_ref_updates===0);
  }
 }
 check("21native2preparation1source1publication",same(kinds,{native:21,preparation:2,publication:1,source:1})||Object.entries({native:21,preparation:2,publication:1,source:1}).every(([k,v])=>kinds[k]===v));
 check("all222 retained import joins",joins===222);
 check("14 regression tests and actual63 corpus",(tests.match(/^    def test_/gm)||[]).length===14&&tests.includes("for name in sorted(audit.RECOGNIZED):")&&!/skipTest\(|@unittest\.skip/.test(tests));
 check("unchanged strict legacy helper reused",source.includes("native43.verify_metadata(value, pin_tuple(profile) + tuple(legacy))"));
 check("no fetch/proof/provider execution",!/(?:subprocess|urlopen|requests\.|\.extractall\(|\.extract\()/.test(source)&&source.includes('"proof_promotion": False'));
 return {schema:"p196-historical63-root-peer-result-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,original_bodies:94,immutable_subtrees:20,retained_source_import_joins:joins,kinds,python:"NOT_RUN",original_zip_bytes_decoded:0,native:"NOT_RUN"};
}
