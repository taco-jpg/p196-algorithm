"use strict";
function check(input,hash){
 const checks=[],add=(label,ok)=>checks.push({label,pass:!!ok}),samePin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const {before,after,regions,oldDeclarations,declarations,oldTypes,types,driver,closure,insertionClosure,insertionContracts,suppliers,adoption}=input;
 let s=before;
 for(const r of regions){add("forward region "+r.name,s.slice(r.at,r.at+r.before.length)===r.before);s=s.slice(0,r.at)+r.after+s.slice(r.at+r.before.length);}
 add("whole forward",s===after);
 for(const r of regions.slice().reverse()){add("inverse region "+r.name,s.slice(r.at,r.at+r.after.length)===r.after);s=s.slice(0,r.at)+r.before+s.slice(r.at+r.after.length);}
 add("whole inverse",s===before);
 add("exact source identity",samePin(hash(after),declarations.source));
 add("sixteen declarations",declarations.declarations.length===16);
 add("nine public seven private",declarations.counts.public===9&&declarations.counts.private===7);
 for(const d of declarations.declarations){
  add("full current declaration "+d.name,after.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add("current declaration hash "+d.name,samePin(hash(d.full_declaration),d.declaration_identity));
  add("current header hash "+d.name,samePin(hash(d.full_header),d.header_identity));
  add("current declaration owner "+d.name,d.source.git_blob===declarations.source.git_blob);
 }
 for(const d of oldDeclarations.declarations){
  const n=declarations.declarations.find(x=>x.name===d.name);
  add("old header retained "+d.name,!!n&&n.full_header===d.full_header);
  if(!["MotifEdge","motif_edge_sound"].includes(d.name))add("old full body retained "+d.name,n.full_declaration===d.full_declaration);
 }
 add("unchanged complete driver",driver===oldTypes.full_driver_utf8&&driver===types.full_driver_utf8);
 for(let i=0;i<types.types.length;i++){
  const t=types.types[i],o=oldTypes.types[i],d=declarations.declarations.find(x=>x.name===t.name);
  add("type/header literal "+t.name,t.complete_type===o.complete_type&&t.complete_header===o.complete_header&&t.full_type===o.full_type);
  add("complete driver example "+t.name,t.full_example===o.full_example&&driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example);
  add("type declaration owner/extent "+t.name,t.source.git_blob===declarations.source.git_blob&&t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16);
 }
 add("ordered audits literal",JSON.stringify(types.ordered_audits)===JSON.stringify(oldTypes.ordered_audits));
 add("all original control fields retained",["start_valid : overflow ≤ 1","prefix : PairPath (initial overflow) a.left outLeft port","loop : PairPath port a.motif outMotif port","suffix : PairPath port a.right outRight finish","terminal : Terminal finish a.center","center_layout : terminalCenter finish a.center = b.center"].every(x=>after.includes(x)));
 add("gain split",after.includes("added_split : added = leftAdded + rightAdded"));
 add("right absorption",after.includes("= motifPower b.motif rightAdded ++ b.right"));
 add("historical cycle obstruction",after.includes("private theorem old_one_sided_cycle_no_gain")&&after.includes("hreturn : left period = left 0"));
 add("main closure thirteen/qualified twelve",closure.modules.length===13&&closure.counts.qualified_parents===12&&closure.counts.pending_parent_sources===0);
 for(const n of closure.modules){
  add("closure source hash "+n.module,samePin(hash(n.full_source_utf8),n.source));
  const imports=Array.from(n.full_source_utf8.matchAll(/^import\s+(P196\.[A-Za-z0-9_.]+)/gm),m=>m[1]);
  add("closure project imports "+n.module,JSON.stringify(imports)===JSON.stringify(n.imports.filter(x=>x.startsWith("P196."))));
 }
 add("current98 exact count",adoption.providers.length===98);
 for(const r of suppliers.rows){
  const p=adoption.providers.find(x=>x.module===r.module);
  if(p)add("current supplier "+r.module,samePin(p.source,r.source)&&samePin(p.object,r.object));
  else add("retained exact old-object custody "+r.module,!!r.current_qualification.whole_readback);
 }
 add("insertion closure fourteen",insertionClosure.modules.length===14&&insertionClosure.counts.pending_parent_sources===1);
 add("insertion exact parent source",insertionClosure.modules.find(x=>x.module===closure.root).source.git_blob===declarations.source.git_blob);
 for(const c of insertionContracts.contracts){
  const n=insertionClosure.modules.find(x=>x.module===c.module);
  add("insertion contract full slice "+c.name,!!n&&n.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  add("insertion contract current owner "+c.name,!!n&&n.source.git_blob===c.source.git_blob);
 }
 return{schema:"P196_MOTIF_TWO_SIDED_SUCCESSOR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,scope:"Pure byte/owner/extent/inverse checks; independent mathematical body peers are separate. No Lean or native execution."};
}
