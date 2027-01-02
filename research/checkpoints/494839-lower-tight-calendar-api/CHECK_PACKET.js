function checkLowerTightCalendarPacket(I,H){
 const d=I.documents,eq=H.equal,checks=[],findings=[],pin=k=>d[k].pin,J=k=>JSON.parse(d[k].raw);
 function ok(topic,label,pass){const row={topic,label,pass:!!pass};checks.push(row);if(!pass)findings.push(row);}
 function same(topic,label,a,b){ok(topic,label,eq(a,b));}
 const roles=Object.keys(d).sort();
 for(const k of roles)same("whole-input","whole immutable bytes "+k,H.textPin(d[k].raw),pin(k));
 const module="P196.OriginalMotifLowerTightCalendar",src=d.source.raw,drv=d.driver.raw,masked=H.maskLean(src);
 const decl=J("declarations"),types=J("types"),contracts=J("contracts"),sdk=J("sdk"),closure=J("closure"),qualification=J("qualification"),parser=J("parser_note");
 const pool=J("providers").providers,current=J("current"),rat=J("ratification"),adoption=J("adoption"),packet=J("packet"),builderMap=J("builder_map");
 const subject={module,source:pin("source"),driver:pin("driver")},authority=Object.fromEntries(["providers","current","adoption","ratification"].map(k=>[k,pin(k)]));
 same("subject","source exact pinned identity",pin("source").git_blob,"52cd25acd9c8d181434f4601ef5001912928f3f4");
 same("subject","driver exact original identity",pin("driver").git_blob,"304ba0e9edc7beb8f237edd3b8115788849872a5");
 same("subject","source and driver byte counts",[pin("source").bytes,pin("driver").bytes],[9506,1320]);
 const packetSubject=packet.modules.find(x=>x.name===module);
 same("subject","external source text",packetSubject.source_text,src);
 same("subject","external driver text",packetSubject.driver_text,drv);
 same("subject","external subject identifiers",[packetSubject.source,packetSubject.driver],[pin("source").git_blob,pin("driver").git_blob]);
 same("subject","external type/audit counts",[packetSubject.types,packetSubject.audits],[6,2]);
 same("subject","only qualified project direct import",[...masked.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()),["P196.SaturatedProfile.WholeWordBridge"]);
 same("subject","driver direct import",[...H.maskLean(drv).matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()),[module]);
 same("subject","own namespace",[...masked.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module]);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000"])ok("subject",option,src.includes(option));
 for(const token of ["sorry","admit","axiom","unsafe","native_decide","implemented_by","extern"])ok("subject","no forbidden proof token "+token,!new RegExp("\\b"+token+"\\b").test(masked));
 same("subject","entire source in declarations",decl.full_source_utf8,src);
 same("subject","entire driver in types",types.full_driver_utf8,drv);
 for(const [name,o]of Object.entries({declarations:decl,types,contracts,closure,qualification}))same("subject",name+" subject tuple",o.subject,subject);
 same("subject","metadata builder identity",builderMap.builder,pin("builder"));
 same("subject","metadata builder helper",builderMap.helper,pin("helper"));
 for(const [k,p]of Object.entries(builderMap.documents))same("whole-input","builder role "+k,p,pin(k));
 same("whole-input","builder complete project owner map",builderMap.project_sources,I.project_sources);
 same("authority","exact provider/current sizes",[pool.length,current.count,current.excluded_source_ids.length],[233,1189,1189]);
 same("authority","provider total object bytes",pool.reduce((n,r)=>n+r.object.bytes,0),134077296);
 for(const k of ["providers","current","adoption"])same("authority","ratified "+k,rat[k],pin(k));
 same("authority","ratified counts",[rat.counts.providers,rat.counts.exclusions,rat.counts.total_object_bytes],[233,1189,134077296]);
 ok("authority","own source remains unqualified",!pool.some(r=>r.module===module||r.source.git_blob===pin("source").git_blob));
 ok("authority","own source remains unconsumed",!current.excluded_source_ids.includes(pin("source").git_blob));
 same("authority","current source ledger sorted",current.excluded_source_ids,[...new Set(current.excluded_source_ids)].sort());
 same("authority","adoption preserves original229",adoption.first229_complete_rows_literal,true);
 for(const [name,o]of Object.entries({contracts,closure,qualification}))same("authority",name+" exact current authority",o.current_authority,authority);
 const byModule=new Map(pool.map((r,i)=>[r.module,{row:r,index:i}]));
 const ownerByModule=Object.fromEntries(I.project_sources.map(x=>[x.module,d[x.role]]));
 function qcheck(label,q,mod){
  const r=byModule.get(mod);
  ok("qualified-suppliers",label+" qualified module exists",!!r);
  if(!r)return;
  same("qualified-suppliers",label+" provider index",q.provider_index,r.index);
  same("qualified-suppliers",label+" full literal provider row",q.provider_row,r.row);
  same("qualified-suppliers",label+" exact providers pin",q.providers,pin("providers"));
  same("qualified-suppliers",label+" exact source and object",[q.source,q.object],[r.row.source,r.row.object]);
  same("qualified-suppliers",label+" imports",q.imports,r.row.imports);
  same("qualified-suppliers",label+" status",q.status,"ACTUAL233_QUALIFIED_EXACT_SOURCE_OBJECT");
 }
 function spans(topic,label,r,w){
  same(topic,label+" whole owner pin",r.source,w.pin);
  ok(topic,label+" integral bounded offsets",Number.isInteger(r.source_start_utf16)&&Number.isInteger(r.source_end_utf16)&&r.source_start_utf16>=0&&r.source_end_utf16>r.source_start_utf16&&r.source_end_utf16<=w.raw.length);
  same(topic,label+" entire declaration slice",w.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  same(topic,label+" entire header slice",w.raw.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);
  same(topic,label+" full header identity",H.textPin(r.full_header),r.header_identity);
  same(topic,label+" full declaration identity",H.textPin(r.full_declaration),r.declaration_identity);
  same(topic,label+" UTF8 start",H.utf8(w.raw.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  same(topic,label+" UTF8 end",H.utf8(w.raw.slice(0,r.source_end_utf16)).length,r.source_end_byte);
 }
 const found=[...masked.matchAll(/^(private )?(theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];
 same("own-declarations","complete declaration order",decl.declarations.map(x=>x.name),found.map(x=>x[3]));
 same("own-declarations","declaration counts",decl.counts,{total:11,public:6,private:5});
 for(const [i,r]of decl.declarations.entries()){
  same("own-declarations",r.name+" source index",r.index,i);
  same("own-declarations",r.name+" name/kind/private/start",[r.name,r.kind,r.private,r.source_start_utf16],[found[i][3],found[i][2],!!found[i][1],found[i].index]);
  same("own-declarations",r.name+" qualified namespace",r.qualified_name,module+"."+r.name);
  spans("own-declarations",r.name,r,d.source);
  same("own-declarations",r.name+" no native credit",r.current_qualification,{status:"OWN_SOURCE_ONLY_UNCOMPILED"});
 }
 const outer=decl.declarations.find(x=>x.name==="outerProjection");
 const exactOuter="private theorem outerProjection (s : Prefix) (e : Nat) :\n    let r := (s.b+(s.c+e)/10)/10\n    (advance s e).1.a=outerNext s.a r ∧\n    (advance s e).2=outerGrow s.a r";
 same("own-declarations","private let header complete",outer.full_header,exactOuter);
 same("own-declarations","private let metadata note header",parser.complete_header,exactOuter);
 same("own-declarations","private let note complete body",parser.complete_declaration,outer.full_declaration);
 same("own-declarations","private let note exact header identity",parser.complete_header_identity,H.textPin(exactOuter));
 same("own-declarations","private let note original helper",[parser.helper,parser.source],[pin("helper"),pin("source")]);
 same("own-declarations","private let note no subject impact",[parser.public_type_impact,parser.actual_calls],[0,0]);
 same("own-declarations","only intended generic-header projection",parser.base_helper_header,"private theorem outerProjection (s : Prefix) (e : Nat) :\n    let r");
 const publicNames=["outerGrow","outerNext","tightRank","tightPhase","lower_tight_closed_outer_calendar","lower_tight_actual_calendar"],pub=decl.declarations.filter(x=>!x.private);
 same("complete-types","six public declarations",pub.map(x=>x.name),publicNames);
 same("complete-types","six complete driver examples",[...H.maskLean(drv).matchAll(/^example\b/gm)].length,6);
 same("complete-types","six types",types.types.length,6);
 same("complete-types","type/audit distinction",types.counts,{full_public_types:6,public_definitions:4,public_theorems:2,axiom_audits:2});
 const norm=s=>s.replace(/\s+/g,"");
 function group(s,start){let depth=0;for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0)return i;}throw Error("complete binder group");}
 function sourceType(h){let t=h.replace(/^(?:theorem|def)\s+\S+\s*/,""),binders=[];while(t.startsWith("(")){let end=group(t,0);binders.push(t.slice(1,end));t=t.slice(end+1).trimStart();}if(!t.startsWith(":"))throw Error("type colon");return{binders,result:t.slice(1).trim()};}
 function binder(s){const i=s.indexOf(":");if(i<0)throw Error("binder colon");return{names:s.slice(0,i).trim().split(/\s+/),type:s.slice(i+1).trim()};}
 function strip(s){s=s.trim();while(s.startsWith("(")&&group(s,0)===s.length-1)s=s.slice(1,-1).trim();return s;}
 function firstArrow(s){let depth=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;if(")]}".includes(s[i]))depth--;if(depth===0&&s[i]==="→")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("complete hypothesis arrow");}
 const presentations=[];
 for(const [i,t]of types.types.entries()){
  const r=pub[i],parsed=sourceType(r.full_header);
  same("complete-types",t.name+" declaration/driver order",[t.index,t.name,t.qualified_name],[i,r.name,r.qualified_name]);
  same("complete-types",t.name+" exact source header",t.complete_source_type,r.full_header);
  same("complete-types",t.name+" quantified type extraction",t.declaration_quantified_type,H.typeFromHeader(r.full_header));
  same("complete-types",t.name+" driver complete example slice",drv.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  same("complete-types",t.name+" driver complete header prefix",t.complete_imported_example.slice(0,t.complete_imported_header.length),t.complete_imported_header);
  same("complete-types",t.name+" exact assignment",t.complete_imported_example.slice(t.complete_imported_example.indexOf(":=")+2).trim(),r.name);
  same("complete-types",t.name+" imported type header",t.complete_imported_header.replace(/^example\s*:\s*/,""),t.complete_imported_type);
  same("complete-types",t.name+" full source/type/example identities",[H.textPin(t.complete_source_type),H.textPin(t.complete_imported_type),H.textPin(t.complete_imported_example)],[t.source_type_identity,t.type_identity,t.example_identity]);
  same("complete-types",t.name+" source byte extents",[t.source_start_byte,t.source_end_byte],[H.utf8(src.slice(0,t.source_start_utf16)).length,H.utf8(src.slice(0,t.source_end_utf16)).length]);
  same("complete-types",t.name+" driver byte extents",[t.driver_start_byte,t.driver_end_byte],[H.utf8(drv.slice(0,t.driver_start_utf16)).length,H.utf8(drv.slice(0,t.driver_end_utf16)).length]);
  if(i<4){
   const result=parsed.binders.flatMap(b=>{const x=binder(b);return x.names.map(()=>x.type);}).concat([parsed.result]).join(" → ");
   same("complete-types",t.name+" exact binder-to-arrow presentation",norm(result),norm(t.complete_imported_type));
   same("complete-types",t.name+" definition no invented audit",[t.source_axiom_audit,t.fully_qualified_axiom_audit],[null,null]);
   presentations.push({name:t.name,definition:true,complete:true});
  }else{
   let rest=t.complete_imported_type.trim();ok("complete-types",t.name+" universal data binder",rest.startsWith("∀"));rest=rest.slice(1).trimStart();const data=[];
   for(let j=0;j<2;j++){let end=group(rest,0);data.push(rest.slice(1,end));rest=rest.slice(end+1).trimStart();}
   same("complete-types",t.name+" exact data parameters",data.map(norm),parsed.binders.slice(0,2).map(norm));
   ok("complete-types",t.name+" complete data binder delimiter",rest.startsWith(","));rest=rest.slice(1).trimStart();
   const hyps=parsed.binders.slice(2).map(binder);
   for(const [j,h]of hyps.entries()){let [part,next]=firstArrow(rest);same("complete-types",t.name+" hypothesis "+j,norm(strip(part)),norm(h.type));rest=next;}
   same("complete-types",t.name+" complete quantified conclusion",norm(rest),norm(parsed.result));
   same("complete-types",t.name+" exact theorem audit",[t.source_axiom_audit,t.fully_qualified_axiom_audit],[r.name,r.qualified_name]);
   presentations.push({name:t.name,data_binder_groups:2,complete_hypotheses:hyps.length,complete_conclusion:true});
  }
 }
 const localAudits=publicNames.slice(4),fullAudits=localAudits.map(n=>module+"."+n);
 same("audits","source exact local audit commands",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),localAudits);
 same("audits","driver exact qualified audit commands",[...drv.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),fullAudits);
 same("audits","packet ordered audit lists",[types.source_axiom_commands,types.driver_axiom_commands,types.ordered_axiom_audits],[localAudits,fullAudits,fullAudits]);
 same("audits","original driver unchanged",types.driver_unchanged,true);
 same("qualified-suppliers","exact project owner count",Object.keys(ownerByModule).length,5);
 for(const [mod,w]of Object.entries(ownerByModule)){
  same("qualified-suppliers",mod+" whole qualified source",w.pin,byModule.get(mod).row.source);
  same("qualified-suppliers",mod+" source imports",[...H.maskLean(w.raw).matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()),byModule.get(mod).row.imports);
 }
 const donor=J("project_donor");
 same("project-contracts","complete project counts",contracts.counts,{contracts:15,whole_sources:5,generated_bindings:4});
 same("project-contracts","exact contract names",contracts.contracts.map(x=>x.qualified_name),["FoldedDecimal.Admissible","OverflowCarryNormalization.iterPairs","P196.Agent4.WholeWord.prefix3","P196.Agent4.Saturation.Prefix","P196.Agent4.Saturation.advance","P196.Agent4.Saturation.Valid","P196.Agent4.Saturation.total","P196.Agent4.WholeWord.overflowAt","P196.Agent4.WholeWord.iterPairs_width_ge","P196.Agent4.WholeWord.iterPairs_prefix_evolution","P196.Agent4.WholeWord.actual_width_overflow_identity","DecimalDigits.carry","DecimalDigits.carry_bounded","CarryHistory.iterPairs_admissible","DecimalWidthGrowth.lowerPotential"]);
 for(const [i,r]of contracts.contracts.entries()){
  spans("project-contracts",r.qualified_name,r,ownerByModule[r.module]);qcheck("contract "+r.qualified_name,r.current_qualification,r.module);
  if(i<14){const old=donor.contracts[r.literal_defining_contract_reuse.index],copy={...r};delete copy.current_qualification;delete copy.literal_defining_contract_reuse;const before={...old};delete before.current_qualification;same("project-contracts",r.qualified_name+" retained entire defining record",copy,before);same("project-contracts",r.qualified_name+" donor pin",r.literal_defining_contract_reuse.document,pin("project_donor"));}
 }
 for(const o of contracts.whole_sources){same("project-contracts",o.module+" whole text",o.full_source_utf8,ownerByModule[o.module].raw);same("project-contracts",o.module+" whole identity",H.textPin(o.full_source_utf8),o.source);}
 for(const g of contracts.generated_declaration_bindings){const r=contracts.contracts[g.contract_index];same("project-contracts",g.name+" exact parent",[g.parent,g.source,g.full_owner],[r.qualified_name,r.source,r.full_declaration]);}
 same("closure","six-node counts",closure.counts,{nodes:6,qualified:5,pending:0,own:1,project_edges:5,standard_edges:2});
 same("closure","topological order",closure.topological_order,closure.nodes.map(x=>x.module));
 for(const [i,n]of closure.nodes.entries()){
  same("closure",n.module+" ordered index",n.index,i);
  same("closure",n.module+" whole source",H.textPin(n.full_source_utf8),n.source);
  same("closure",n.module+" exact imports",[...H.maskLean(n.full_source_utf8).matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()),n.imports);
  if(i<5){qcheck("closure "+n.module,n.qualification,n.module);same("closure",n.module+" qualified object",n.object,byModule.get(n.module).row.object);}
  else same("closure","own uncompiled node",[n.module,n.source,n.full_source_utf8,n.status,n.qualification,n.object],[module,pin("source"),src,"OWN_SOURCE_ONLY_UNCOMPILED",null,null]);
  for(const dep of n.imports.filter(x=>x.startsWith("P196.")))ok("closure",n.module+" earlier project dependency "+dep,closure.topological_order.indexOf(dep)>=0&&closure.topological_order.indexOf(dep)<i);
 }
 same("closure","all project edges",closure.edges,closure.nodes.flatMap(n=>n.imports.filter(x=>x.startsWith("P196.")).map(dep=>({from:n.module,to:dep}))));
 same("closure","all standard edges",closure.standard_edges,closure.nodes.flatMap(n=>n.imports.filter(x=>!x.startsWith("P196.")).map(dep=>({from:n.module,to:dep,status:"LEAN_4_19_STDLIB"}))));
 same("closure","no pending parents",[closure.reviewed_pending_parents,qualification.pending],[[],[]]);
 same("closure","qualified list exact",qualification.qualified,closure.nodes.slice(0,5).map(x=>x.qualification));
 same("closure","own no native credit",[qualification.own_source_uncompiled,qualification.prior_provider_compiler_invocations],[true,0]);
 const base=J("sdk_four"),upper=J("sdk_upper"),sdkOwners=Object.fromEntries(sdk.whole_sources.map(x=>[x.module,x]));
 same("sdk","complete selected SDK counts",sdk.counts,{contracts:106,whole_sdk_owners:16,generated_bindings:16});
 same("sdk","101 entire retained SDK contracts",sdk.contracts.slice(0,101),base.contracts);
 same("sdk","15 entire retained official sources",sdk.whole_sources.slice(0,15),base.whole_sources);
 same("sdk","five added SDK names",sdk.contracts.slice(101).map(x=>x.qualified_name),["Nat.le_trans","congrFun","Eq.trans","List.range","List.mem_range"]);
 for(const o of sdk.whole_sources){same("sdk",o.module+" full official bytes",H.textPin(o.full_source_utf8),o.source);ok("sdk",o.module+" official exact v4.19 origin",/^https:\/\/(?:raw\.githubusercontent\.com|github\.com)\/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\/src\//.test(o.official_url));}
 for(const [i,r]of sdk.contracts.entries()){const o=sdkOwners[r.module];ok("sdk","SDK "+i+" exact whole owner exists",!!o);if(o)spans("sdk","SDK "+i+" "+(r.qualified_name||r.name),r,{raw:o.full_source_utf8,pin:o.source});}
 for(const i of [102,103]){const r=sdk.contracts[i],copy={...r};delete copy.literal_reuse;same("sdk",r.qualified_name+" upper exact retained contract",copy,upper.contracts[r.literal_reuse.index]);same("sdk",r.qualified_name+" upper pin",r.literal_reuse.document,pin("sdk_upper"));}
 const range=sdkOwners["Init.Data.List.Nat.Range"];same("sdk","new range whole source pin",range.source,pin("sdk_range"));same("sdk","new range whole bytes",range.full_source_utf8,d.sdk_range.raw);
 for(const g of sdk.generated_declaration_bindings){const index=g.contract_index??g.owner_contract_index,r=sdk.contracts[index];ok("sdk",g.name+" bounded generated owner index",Number.isInteger(index)&&index>=0&&index<sdk.contracts.length);if(r){same("sdk",g.name+" exact generated parent",[g.parent??g.owner,g.source],[r.qualified_name,r.source]);if(Object.prototype.hasOwnProperty.call(g,"full_owner"))same("sdk",g.name+" complete embedded owner",g.full_owner,r.full_declaration);else{same("sdk",g.name+" retained indexed-owner shape",g.kind,"GENERATED_FROM_COMPLETE_DEFINING_CONTRACT");same("sdk",g.name+" exact indexed-owner module",g.module,r.module);}}}
 same("sdk","retained generated SDK subset",sdk.generated_declaration_bindings.slice(0,11),base.generated_declaration_bindings.filter(x=>x.kind!=="OWN_STRUCTURE_DERIVING_DECIDABLE_EQ"));
 same("sdk","ordinary decide full resolution",sdk.decide_resolution,base.decide_resolution);
 same("sdk","ordinary decide official owner",sdk.decide_resolution.correct_official_owner,sdkOwners["Lean.Elab.Tactic.ElabTerm"].source);
 ok("sdk","ordinary by-decide proof only",/private theorem tightTable[\s\S]*?:= by\s+decide/.test(src)&&!/\bnative_decide\b/.test(masked));
 ok("sdk","local nested range loop retained",sdk.contracts[104].full_declaration.includes("where\n  loop : Nat → List Nat → List Nat"));
 const own=new Map(decl.declarations.map(x=>[x.name,x]));
 for(const [name,needles]of [["prefixBudget",["induction p","localTable","omega"]],["tightEach",["prefixBudget","localTable","hpeq","hlast"]],["lower_tight_closed_outer_calendar",["tightEach","Nat.le_trans","hmon","hrank","hphase","hclock","rw [hc] at hclose"]],["outerProjection",["unfold advance outerNext outerGrow","split <;> simp_all"]],["lower_tight_actual_calendar",["CarryHistory.iterPairs_admissible","iterPairs_width_ge","carry_bounded","iterPairs_prefix_evolution","actual_width_overflow_identity","congrFun hg i","lower_tight_closed_outer_calendar"]]])for(const needle of needles)ok("proof-interface",name+" retained source link "+needle,own.get(name).full_declaration.includes(needle));
 const zero={source_compiler_invocations:0,imported_driver_invocations:0,native:0,original_endpoints:0,ref_mutations:0};
 for(const [name,o]of Object.entries({declarations:decl,types,sdk,closure}))same("execution-boundary",name+" metadata-only execution",o.execution,zero);
 same("execution-boundary","source unchanged",decl.source_unchanged,true);
 return{schema:"LOWER_TIGHT_CALENDAR_FULL_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"CLOSED_PURE_STATIC_PACKET_PENDING_DISTINCT_REVIEW_AND_NATIVE",subject,comparisons:checks.length,findings,checks,whole_input_documents:roles.length,whole_input_bytes:roles.reduce((n,k)=>n+pin(k).bytes,0),complete_type_presentations:presentations,counts:{public_types:6,ordered_axiom_audits:2,project_contracts:15,SDK_contracts:106,whole_SDK_owners:16,qualified_suppliers:5,pending_suppliers:0},scope:"Whole text/hash/span comparisons and full imported-type presentation checks. Source proofs, decide, omega, actual dynamics, compiler, observer and adopter are never executed.",execution:zero};
}
