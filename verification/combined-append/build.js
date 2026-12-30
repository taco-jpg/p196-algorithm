return function combine(H, tablesByName, profilesByName) {
 const names=["4073","cp268625","intake1755"],aliases=["retained_predecessor_aliases","within_attachment_aliases","inline_originals","opaque_content_aliases"];
 const checks=[];function need(v,label){checks.push({label,pass:!!v});if(!v)throw Error(label);}
 const table={schema:"p196.declared-post09c8-new-files.v1",status:"SOURCE_ONLY_COMBINED_EXACT_ACCEPTED_PHYSICAL_TABLES",source_base:null,source_target:null,stages:[],new_files:[],retained_predecessor_aliases:[],within_attachment_aliases:[],inline_originals:[],opaque_content_aliases:[],counts:{},source_tables:{},qualification:"The complete original tables remain immutable provenance. Only their ordered stages, literal addition rows and exact alias rows with explicit original stage assignment are combined. This is source selection, not successful ledger DATA, execution authority or native acceptance.",current_runtime:null,authority:null};
 let previous=null,baseCount=0,finalCount=0;const paths=new Set(),stageNames=new Set(),aliasChanges=[],physical=[];
 for(const name of names){
  const raw=tablesByName[name],T=JSON.parse(raw),P=JSON.parse(profilesByName[name]);
  need(JSON.stringify(H.pin(raw))===JSON.stringify(P.table),"whole-table-"+name);
  need(JSON.stringify(T.source_base)===JSON.stringify(P.source_base)&&JSON.stringify(T.source_target)===JSON.stringify(P.source_target),"profile-targets-"+name);
  if(previous)need(JSON.stringify(previous)===JSON.stringify(T.source_base),"table-chain-"+name);else{table.source_base=T.source_base;baseCount=T.counts.base_files;}
  need(T.counts.modified===0&&T.counts.deleted===0&&T.counts.added===T.new_files.length,"addition-only-"+name);
  table.source_target=T.source_target;previous=T.source_target;finalCount=T.counts.target_files;
  for(const stage of T.stages){need(!stageNames.has(stage.name),"unique-stage-"+stage.name);stageNames.add(stage.name);table.stages.push(stage);}
  for(const row of T.new_files){need(!paths.has(row.path),"unique-addition-"+row.path);paths.add(row.path);table.new_files.push(row);}
  for(const kind of aliases)for(let i=0;i<(T[kind]||[]).length;i++){
   const before=T[kind][i],stage=before.stage===undefined?T.stages[T.stages.length-1].name:before.stage;
   need(T.stages.some(s=>s.name===stage),"alias-stage-"+name+"-"+kind+"-"+i);
   const after=before.stage===undefined?{...before,stage}:before;
   if(before.stage===undefined)aliasChanges.push({table:name,kind,index:i,before,after,rule:"Make the original table's implicit last-stage default explicit; all previous fields and identities are literal."});
   table[kind].push(after);
  }
  table.source_tables[name]={table:H.pin(raw),profile:H.pin(profilesByName[name]),schema:T.schema,source_base:T.source_base,source_target:T.source_target,counts:T.counts};
  physical.push(...P.stage_proofs);
 }
 table.counts={added:table.new_files.length,modified:0,deleted:0,base_files:baseCount,target_files:finalCount,
  retained_predecessor_aliases:table.retained_predecessor_aliases.length,within_attachment_aliases:table.within_attachment_aliases.length,
  inline_originals:table.inline_originals.length,opaque_content_aliases:table.opaque_content_aliases.length,
  total_aliases:aliases.reduce((n,k)=>n+table[k].length,0)};
 need(table.stages.length===4&&table.new_files.length===6453&&finalCount===68450&&baseCount===61997,"exact-combined-counts");
 need(table.counts.total_aliases===1391&&aliasChanges.length===37,"complete-alias-domain");
 let offset=0,prior=table.source_base;for(const stage of table.stages){
  need(stage.before_commit===prior.commit&&stage.before_tree===prior.tree,"complete-stage-chain-"+stage.name);
  const rows=table.new_files.slice(offset,offset+stage.added);need(rows.length===stage.added&&rows.every(r=>r.post09c8_stage===stage.name),"literal-stage-row-domain-"+stage.name);
  offset+=stage.added;prior={commit:stage.after_commit,tree:stage.after_tree};
 }
 need(offset===6453&&JSON.stringify(prior)===JSON.stringify(table.source_target),"final-stage");
 const allowedArrays=new Set(["stages","new_files",...aliases]);need(Object.entries(table).every(([k,v])=>!Array.isArray(v)||allowedArrays.has(k)),"recognized-top-level-arrays");
 const tableRaw=JSON.stringify(table,null,2)+"\n",profile=JSON.parse(profilesByName["4073"]);
 profile.table=H.pin(tableRaw);profile.table_schema=table.schema;profile.source_target=table.source_target;
 profile.stages=table.stages;profile.counts=table.counts;profile.continuation_key="accepted_intake_append_"+profile.table.git_blob;profile.stage_proofs=physical;
 const profileRaw=JSON.stringify(profile,null,2)+"\n";
 const binding={schema:"p196.ledger-append.input-binding.v1",status:"UNBOUND_PENDING_SUCCESSFUL_INPUT",profile:H.pin(profileRaw),
  input_kind:"post14d",source_base:profile.source_base,source_target:profile.source_target,source_input_files:null,Root_DATA_adoption:null,current_successful_input:null,execution_authority:null,
  qualification:"Root must bind one complete genuine successful post14d input and its separate DATA adoption. The one combined append retains all four physical stages and emits only two byte insertions; no intermediate Root DATA is manufactured."};
 return{table:tableRaw,profile:profileRaw,binding:JSON.stringify(binding,null,2)+"\n",correspondence:{source_tables:table.source_tables,addition_rows_literal:true,stages_literal:true,explicit_alias_stage_pairs:aliasChanges,other_alias_fields_literal:true,physical_adoptions_literal:true},checks,check_count:checks.length,current_Python:null,actual_input:null};
};
