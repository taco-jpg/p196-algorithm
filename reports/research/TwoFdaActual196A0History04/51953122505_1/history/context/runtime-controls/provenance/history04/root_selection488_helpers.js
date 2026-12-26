function(input,pin){
const {cut,prior,delta,registry,priorRegistry,metadata,priorMetadata,texts,admission}=input,checks=[];
const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),peq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
const ds=delta.delta,forward={},backward={},changes=new Map(ds.records.map(x=>[x.key,x]));
for(const k of ds.after_order){const r=changes.get(k);if(r){ck("delta current field "+k,r.after_exists===true&&eq(cut[k],r.after));forward[k]=r.after;}else forward[k]=prior[k];}
for(const k of ds.before_order){const r=changes.get(k);if(r){ck("delta prior field "+k,r.before_exists===true&&eq(prior[k],r.before));backward[k]=r.before;}else backward[k]=cut[k];}
ck("forward whole cut exact",eq(forward,cut));ck("reverse whole cut exact",eq(backward,prior));
ck("forward raw pin",peq(pin(JSON.stringify(forward,null,2)+"\n"),delta.current));
ck("reverse raw pin",peq(pin(JSON.stringify(backward,null,2)+"\n"),delta.baseline));
ck("140 ordered pairs",registry.pairs.length===140&&registry.count===140);
for(let i=0;i<139;i++)ck("prior pair "+i+" unchanged",eq(registry.pairs[i],priorRegistry.pairs[i]));
const oldNames=Object.keys(priorMetadata.modules),newNames=Object.keys(metadata.modules);
ck("140 module metadata order",eq(newNames.slice(0,139),oldNames)&&newNames.length===140);
for(const n of oldNames)ck("prior metadata "+n+" unchanged",eq(metadata.modules[n],priorMetadata.modules[n]));
const n=admission.module,pair=registry.pairs[139],m=metadata.modules[n];
ck("sole added pair exact",pair.module===n&&pair.source_sha256===admission.source.sha256&&pair.object_sha256===admission.object.sha256);
ck("sole added metadata exact",m.source_record.blob===admission.source.blob&&m.object_record.blob===admission.object.blob&&m.source_bytes===admission.source.bytes&&m.object_bytes===admission.object.bytes&&m.root_admission.blob===input.admissionPin.blob);
ck("new pair no target rebuild",!cut.targets[n]&&m.new_compilation===false);
const raw=Object.values(metadata.modules).reduce((s,x)=>s+x.source_bytes+x.object_bytes,0);
ck("exact raw input bytes",raw===73743076&&cut.counts.accepted_raw_member_bytes===raw);
ck("all280 members",cut.counts.accepted_members===Object.keys(metadata.modules).length*2);
const targetNames=Object.keys(cut.targets),seenTargets=new Set(),allEdges=[];
ck("13 targets",targetNames.length===13&&cut.counts.targets===13);
let sourceBytes=0,prints=0;
for(const name of targetNames){
const t=cut.targets[name],b=texts[name];ck("source "+name,peq(pin(b),t.source));
const imports=[...b.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);ck("imports "+name,eq(imports,t.imports));
const ep=[...b.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].startsWith(t.namespace+".")?x[1]:t.namespace+"."+x[1]);ck("prints "+name,eq(ep,t.endpoints));
ck("options "+name,eq(b.match(/^set_option .+$/gm)||[],t.resource_options));
ck("no proof escapes "+name,!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide/.test(b.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
sourceBytes+=t.source.bytes;prints+=t.endpoints.length;
if(prior.targets[name]&&!["P196.Actual196AZeroInterior","P196.Actual196AZeroEarlierClock"].includes(name))ck("old blocked target unchanged "+name,eq(t,prior.targets[name]));
for(const dep of imports)if(dep!=="Std")allEdges.push([name,dep]);
}
ck("exact source bytes and prints",sourceBytes===265535&&prints===28&&cut.counts.source_bytes===sourceBytes&&cut.counts.prints===prints);
ck("16 direct project edges",allEdges.length===16&&eq(allEdges,cut.target_project_edges.map(x=>[x.from,x.to])));
for(const e of cut.target_project_edges){const group=Object.entries(cut.groups).find(([,g])=>(g.order||g.target_order).includes(e.from))?.[0];ck("edge ownership "+e.from+"->"+e.to,e.group===group&&e.kind===(metadata.modules[e.to]?"accepted_input":"earlier_same_group"));}
const summaries=[];
for(const [g,group]of Object.entries(cut.groups)){
const order=group.order||group.target_order,seen=new Set(Object.keys(metadata.modules));let gp=0;
ck("group order exists "+g,Array.isArray(order));
for(const name of order){ck("group target once "+name,!!cut.targets[name]&&!seenTargets.has(name));seenTargets.add(name);const t=cut.targets[name];for(const dep of t.imports)ck("topological same-group edge "+name+"->"+dep,dep==="Std"||seen.has(dep));seen.add(name);gp+=t.endpoints.length;}
const visited=new Set(),active=new Set(),cycles=[],missing=[],edges=[];function dfs(x){if(active.has(x)){cycles.push(x);return;}if(visited.has(x))return;const r=cut.targets[x]||metadata.modules[x];if(!r){missing.push(x);return;}visited.add(x);active.add(x);for(const d of r.imports||[]){if(d==="Std")continue;edges.push([x,d]);dfs(d);}active.delete(x);}order.forEach(dfs);
const ac=[...visited].filter(x=>!!metadata.modules[x]).length,tc=visited.size-ac;
const expected=input.intake.groups[g];
ck("group closure "+g,cycles.length===0&&missing.length===0&&ac===expected.accepted_closure&&tc===expected.target_closure&&edges.length===expected.project_edges);
ck("group counts "+g,order.length===expected.target_count&&gp===expected.prints);
summaries.push({group:g,targets:order.length,prints:gp,accepted:ac,pending:tc,project_edges:edges.length});
}
ck("groups partition all targets",seenTargets.size===13&&targetNames.every(x=>seenTargets.has(x)));
ck("exact final History03 parent",cut.parent.commit===admission.original.final_report&&cut.parent.root_tree==="7721345384f160444fae0f6ea2f959d091eea3e5");
return{schema:"p196-history04-root-selection-data-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,pass:checks.every(x=>x.pass),groups:summaries,source_bytes:sourceBytes,prints,input_raw_bytes:raw,old_binary_decodes:0};
}
