return function(H,F){
 const conditions=[];const need=(v,label)=>{conditions.push({label,passed:!!v});if(!v)throw Error(label);};
 const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>canon(a)===canon(b),pin=raw=>H.pin(raw),parse=key=>JSON.parse(F[key]);
 const source=F["register_exact_metadata.py"],tests=F["test_compose_metadata_owners.py"];
 const m=/CONTRACT = json.loads\(r'''([\s\S]*?)'''\)/.exec(source);need(!!m,"constructor-fixed-contract");
 const C=JSON.parse(m[1]),R=parse("observation.json"),Q=parse("query-receipt.json"),T=parse("query-terminal.json"),W=parse("path-packet.json");
 for(const [key,p]of [["observation.json",C.owner_report],["query-receipt.json",C.query_receipt],["path-packet.json",C.path_membership_packet],["before-language.json",C.current_subject],["inspect_metadata_owner.py",C.query_helper],["row.json",C.exact_new_file_row_identity]])
  need(same(pin(F[key]),p),"whole:"+key);
 need(same(pin(F["query-terminal.json"]),Q.outputs["terminal.json"]),"whole:query-terminal");
 need(same(C.exact_new_file_row,parse("row.json")),"exact-registration-row");
 need(same(C.original_owners,{moves:[],edits:[],new_files:[]})&&C.original_owner_established===false&&C.original_owner_category==="undeclared","admission-retains-unowned-fact");
 need(R.owner_category==="undeclared"&&R.owner_established===false&&same(R.owners,C.original_owners)&&R.baseline_leaf===null&&R.baseline_payload===null&&R.owner_admission===null,"actual-observation-remains-undeclared");
 need(Q.status==="SUCCESS"&&Q.source_helper_exit===0&&Q.owned_Python_case_count===20&&Q.owner_established===false&&Q.owner_category==="undeclared"&&Q.owner_admission===null,"actual-query-success-is-not-ownership");
 need(T.status==="SUCCESS"&&same(T.report,C.owner_report)&&same(T.input_ledger,C.input_ledger)&&T.owner_established===false&&T.refs_changed===false,"actual-query-terminal");
 for(const [r,k,p]of [[R,"input_ledger",C.input_ledger],[R,"current_subject",C.current_subject],[R,"Root_DATA_adoption",C.original_DATA],[R,"current_helper",C.query_helper],[Q,"current_helper",C.query_helper],[Q,"ledger",C.input_ledger],[W,"ledger",C.input_ledger],[W,"Root_DATA_adoption",C.original_DATA]])
  need(same(r[k],p),"fixed-join:"+k+":"+conditions.length);
 const concat=parts=>{const out=new Uint8Array(parts.reduce((n,p)=>n+p.length,0));let i=0;for(const p of parts){out.set(p,i);i+=p.length;}return out;};
 const hex=s=>new Uint8Array(s.match(/../g).map(x=>parseInt(x,16)));
 const compare=(a,b)=>{const x=H.utf8(a),y=H.utf8(b);for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;};
 function proof(w,which,expectPresent){
  const binding=C[which==="current"?"source":"baseline"];need(same(w.binding,binding)&&w.path===C.subject,"path-fixed-binding:"+which);
  const c=JSON.parse(w.commit_provider_utf8);need(c.sha===binding.commit&&c.tree.sha===binding.tree,"path-commit-root:"+which);
  let expected=binding.tree,prefix="",observed=[];const parts=C.subject.split("/");
  for(let i=0;i<parts.length;i++){
   const step=w.directories[i];need(step&&step.path===prefix,"ordered-path:"+which+":"+i);
   const provider=JSON.parse(step.provider_utf8);need(provider.sha===expected&&provider.truncated===false,"whole-tree-provider:"+which+":"+i);
   const entries=provider.tree,seen=new Set();const modes={"040000":"tree","100644":"blob","100755":"blob","120000":"blob","160000":"commit"};
   for(const row of entries){need(typeof row.path==="string"&&!row.path.includes("/")&&!row.path.includes("\0")&&!["",".",".."].includes(row.path)&&!seen.has(row.path)&&modes[row.mode]===row.type&&/^[a-f0-9]{40}$/.test(row.sha),"tree-entry:"+which+":"+i+":"+row.path);seen.add(row.path);}
   const sorted=[...entries].sort((a,b)=>compare(a.path+(a.type==="tree"?"/":""),b.path+(b.type==="tree"?"/":"")));
   const bytes=concat(sorted.map(row=>concat([H.utf8((row.mode==="040000"?"40000":row.mode)+" "+row.path+"\0"),hex(row.sha)])));
   need(H.sha1(concat([H.utf8("tree "+bytes.length+"\0"),bytes]))===expected,"raw-tree-rehash:"+which+":"+i);
   const claimed=R.path_membership_witnesses[which].directories[i];
   need(claimed.git_tree===expected&&claimed.raw_tree_bytes===bytes.length&&claimed.entries===entries.length&&same(claimed.complete_provider,pin(step.provider_utf8)),"actual-path-directory-receipt:"+which+":"+i);
   const row=entries.find(x=>x.path===parts[i]);
   if(!row){need(!expectPresent&&i===parts.length-1&&w.directories.length===i+1,"exact-absence:"+which);return false;}
   if(i===parts.length-1){need(expectPresent&&row.mode==="100644"&&row.type==="blob"&&row.sha===C.current_subject.git_blob&&row.size===C.current_subject.bytes&&w.directories.length===i+1,"exact-present-body:"+which);return true;}
   need(row.type==="tree","directory-step:"+which+":"+i);expected=row.sha;prefix=parts.slice(0,i+1).join("/");
  }
  throw Error("unclosed-path");
 }
 need(proof(W.current,"current",true)===true&&proof(W.baseline,"baseline",false)===false,"whole-six-tree-membership");
 need(same(Q.path_witnesses.membership_evidence,R.path_membership_witnesses)&&Q.path_witnesses.complete_packet_utf8===F["path-packet.json"],"receipt-complete-witness");
 const fn=new Function(F["function-regions.js"])(),before=fn(F["before-tests.py"]),after=fn(tests),functions=fn(source);
 for(const [name,r]of Object.entries(before))if(/^MetadataOwners\.test\d+_/.test(name))
  need(after[name]?.body===r.body,"literal-prior-test:"+name);
 const names=Object.keys(after).filter(n=>/^MetadataOwners\.test\d+_/.test(n));need(names.length===31&&new Set(names).size===31,"31-owned-Python-cases-unrun");
 need(Object.keys(functions).length===6,"six-registration-functions");
 const predicates={
  admitted_registration:["DISTINCT_REGISTRATION_NOT_OWNER_OBSERVATION","LITERAL_UNDECLARED_OBSERVATION","RECOMPUTED_ORIGINAL_SIX_TREE_WITNESS","EXACT_ACTUAL_QUERY_RECEIPT","ORIGINAL_UNDECLARED_TERMINAL_LITERAL"],
  unowned_document:["REGISTRATION_BASELINE_OWNER_COLLISION","REGISTRATION_EXISTING_OWNER:","REGISTRATION_OWNER_INDEX_COLLISION"],
  insert_row:["ONE_LITERAL_REGISTRATION_ROW","REGISTRATION_CURRENT_PHYSICAL_TUPLE","REGISTRATION_PRESERVES_EVERY_PRIOR_BYTE","WHOLE_REGISTRATION_INSERTION_INVERSE","ALL_PRIOR_REGISTRATION_ROWS_LITERAL:","EXACT_DERIVED_INSERTED_OWNER"],
  register:["EXACT_WHOLE_UNDECLARED_QUERY_REPRODUCED","CONTRACT[\"input_ledger\"]"]
 };
 for(const [name,labels]of Object.entries(predicates))for(const label of labels)need(functions[name].body.includes(label),"source-predicate:"+name+":"+label);
 for(const text of ['E.array_splices(text,"new_files"','body[:-3]','patches[0]["old"]==""','L.restore_edits(after,patches)==raw','P.encode(observed)==evidence["report_raw"]','E.logical_current_check','P.path_membership','derived["status"]="DERIVED_FROM_EXACT_REGISTRATION_INSERTION"'])
  need(source.includes(text),"literal-primitive:"+text);
 need(!/(subprocess|urlopen|requests\.|os\.system|Popen|git push|create_blob)/.test(source),"constructor-has-no-transport-or-execution");
 const models=[];
 function model(input,row,baseline,tuple,expected){
  let result="PASS",afterRaw=null;
  try{
   if(!same(row,C.exact_new_file_row))throw Error("row");
   if(baseline.includes(C.subject))throw Error("baseline");
   if(input.new_files.some(r=>r.path===C.subject)||input.moves.some(r=>r.new_path===C.subject)||input.edits.some(r=>r.path===C.subject))throw Error("owner");
   if(!same(tuple,{mode:"100644",git_blob:C.current_subject.git_blob,bytes:C.current_subject.bytes}))throw Error("tuple");
   const raw=JSON.stringify(input,null,2)+"\n",needle='"new_files": [',begin=raw.indexOf(needle)+needle.length;
   const end=raw.indexOf("]",begin);let at=end;while(at>begin&&/\s/.test(raw[at-1]))at--;
   const insert=(input.new_files.length?",\n    ":"\n    ")+JSON.stringify(row,null,2).replace(/\n/g,"\n    ");
   afterRaw=raw.slice(0,at)+insert+raw.slice(at);
   need(same(JSON.parse(afterRaw).new_files,input.new_files.concat([row])),"model-exact-append:"+models.length);
   need(afterRaw.slice(0,at)+afterRaw.slice(at+insert.length)===raw,"model-whole-inverse:"+models.length);
  }catch(e){result="REFUSED";}
  need(result===expected,"registration-model:"+models.length);
  models.push({expected,result,qualification:"JavaScript model only, not Python execution"});
 }
 const base={schema_version:1,base_commit:C.baseline.commit,moves:[],edits:[],new_files:[],accepted_post14d_integration:{literal:true}};
 const tuple={mode:"100644",git_blob:C.current_subject.git_blob,bytes:C.current_subject.bytes};
 model(base,C.exact_new_file_row,[],tuple,"PASS");
 model({...base,new_files:[{path:"docs/other.json",mode:"100644",blob:"1".repeat(40),reason:"owned"}]},C.exact_new_file_row,[],tuple,"PASS");
 model({...base,new_files:[C.exact_new_file_row]},C.exact_new_file_row,[],tuple,"REFUSED");
 model(base,{...C.exact_new_file_row,path:"docs/other.json"},[],tuple,"REFUSED");
 model(base,C.exact_new_file_row,[C.subject],tuple,"REFUSED");
 model({...base,moves:[{new_path:C.subject}]},C.exact_new_file_row,[],tuple,"REFUSED");
 model({...base,edits:[{path:C.subject}]},C.exact_new_file_row,[],tuple,"REFUSED");
 model(base,C.exact_new_file_row,[],{...tuple,mode:"100755"},"REFUSED");
 return {schema:"p196.one-path-registration.source-checks.v1",status:"PASS_SOURCE_ONLY",conditions,condition_count:conditions.length,models,model_count:models.length,current_Python:null,current_registration_runtime:null,current_Root_registration_admission:null};
};
