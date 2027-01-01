function w8Check(cfg,files,helperSource){
 const {H,P}=Function(helperSource)(),rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,passed,detail)=>rows.push({name,passed:passed===true,...(detail===undefined?{}:{detail})});
 const raw=k=>files[cfg.roles[k].git_blob],read=k=>JSON.parse(raw(k));
 check("helper",eq(H.ident(helperSource),cfg.helper));
 for(const[k,id]of Object.entries(cfg.roles))check("identity:"+k,typeof files[id.git_blob]==="string"&&eq(H.ident(files[id.git_blob]),id));
 const s=raw("SOURCE"),a=read("API"),pa=read("PARENT_API"),gen=read("GENERATOR"),iv=read("INVERSE"),sup=read("SUPPLY"),arg=read("ARGUMENT"),hist=read("HISTORY");
 const own=a.declarations,used=a.used_contracts,old=[...pa.declarations,...pa.used_contracts],pub=own.filter(d=>!d.header.startsWith("private "));
 check("selection",eq(a.source,cfg.roles.SOURCE)&&eq(a.public,cfg.roles.PUBLIC)&&eq(a.full,cfg.roles.FULL)&&eq(a.generator,cfg.roles.GENERATOR));
 check("contract_counts",own.length===9&&used.length===383&&new Set([...own,...used].map(d=>d.owner)).size===78);
 for(const d of own)check("own:"+d.name,eq(P.apiDecl(s,d.name,cfg.roles.SOURCE.git_blob,d.kind),d));
 for(let i=0;i<used.length;i++)check("inherited:"+i,eq(used[i],old[i]));
 const opened=s.split("\n").filter(l=>l.startsWith("open ")).flatMap(l=>l.slice(5).trim().split(/\s+/)),plain=P.scanLean(s),ownNames=new Set(own.map(d=>d.name)),direct=[];
 for(const d of used){
  if(d.header.startsWith("private ")||ownNames.has(d.name))continue;
  const re=new RegExp("(?<![\\w.])"+d.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?![\\w])","u");
  if(re.test(plain)&&!direct.some(x=>x.qualified===d.qualified))direct.push({name:d.name,qualified:d.qualified,namespace:d.namespace,owner:d.owner,visible:opened.includes(d.namespace)||d.namespace===a.namespace});
 }
 check("direct65_inventory",direct.length===65&&eq(direct,a.direct_interface_visibility));
 for(const d of direct)check("namespace:"+d.qualified,d.visible===true);
 const owners={FOUNDATION:["Admissible","carry","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"],SYSTEM:["EightEntrySystem"],COUPLED:["CoupledPortTransition"],GROWING:["SameGrowingCoupledContext","GrowingAdjacentTransition"],ANCESTOR_SOURCE:["KappaZeroTwelveBackwardPhaseAt"],PARENT_SOURCE:["KappaZeroTwelveSeventeenPriorOneAt"]};
 for(const[k,names]of Object.entries(owners))for(const n of names){const d=used.find(x=>x.name===n&&x.owner===cfg.roles[k].git_blob);check("actual_owner:"+n,!!d&&eq(P.apiDecl(raw(k),n,d.owner,d.kind),d));}
 check("direct_import",a.direct_imports.length===1&&s.startsWith("import "+a.direct_imports[0].module_path+"\n")&&eq(a.direct_imports[0].source,cfg.roles.PARENT_SOURCE));
 check("own_namespace",s.includes("namespace "+a.namespace+"\n")&&s.endsWith("end "+a.namespace+"\n")&&a.module_path==="P196."+a.namespace);
 for(const k of ["SOURCE","PUBLIC","FULL"])check("options:"+k,raw(k).includes("set_option autoImplicit false")&&raw(k).includes("set_option Elab.async false"));
 const pb=P.assertionBlocks(raw("PUBLIC")),fb=P.assertionBlocks(raw("FULL")),ob=P.assertionBlocks(raw("PARENT_FULL"));
 check("public5",pub.length===5&&pb.length===5);check("parent704",ob.length===704);
 for(let i=0;i<pub.length;i++)check("public_full:"+pub[i].name,pb[i]===P.publicExample(pub[i])&&fb[ob.length+i]===pb[i]&&gen.public_examples[i].text===pb[i]);
 for(let i=0;i<ob.length;i++)check("inherited_assertion:"+i,fb[i]===ob[i]);
 check("public_generator",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix===raw("PUBLIC"));
 check("full_generator",gen.full_prefix+raw("PARENT_FULL")+gen.full_suffix===raw("FULL"));
 check("own_audit_open",gen.public_prefix.includes("open "+a.namespace+"\n")&&gen.full_suffix.indexOf("open "+a.namespace+"\n")<gen.full_suffix.indexOf("example"));
 function count(body){
  let args=0,terminal=0,recursive=0,constructor=0;const bs=P.assertionBlocks(body);
  for(const b of bs){
   const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;let depth=0,at=-1;
   for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
   if(at<0)throw Error("assertion proof boundary");const p=t.slice(at+2).trim();
   if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(p))terminal++;
   else if(/\brfl\b/.test(p))recursive++;
   else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p))constructor++;
  }
  const scan=P.scanLean(body);let start=false,leading=0,late=0;
  for(const l of scan.split("\n")){if(/^\s*import\b/.test(l)){if(start)late++;else leading++;}else if(l.trim()&&!/^\s*prelude\b/.test(l))start=true;}
  return{assertions:bs.length,args,terminal,recursive,constructor,bodies:terminal+recursive+constructor,leading,late,axioms:(scan.match(/^#print axioms /gm)||[]).length};
 }
 const pc=count(raw("PUBLIC")),fc=count(raw("FULL"));
 check("public_census",eq(pc,{assertions:5,args:70,terminal:3,recursive:0,constructor:0,bodies:3,leading:1,late:0,axioms:5}),pc);
 check("full_census",eq(fc,{assertions:709,args:8160,terminal:405,recursive:5,constructor:1,bodies:411,leading:116,late:0,axioms:1108}),fc);
 check("api_census",eq(a.counts.public,[5,70,3])&&eq(a.counts.full,[709,8160,411])&&a.counts.terminal_subset===405&&a.counts.recursive===5&&a.counts.constructor===1);
 check("five_source_queries",eq([...plain.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pub.map(x=>x.qualified)));
 check("three_donors",a.copied_private.length===3&&iv.exact_copies.length===3);
 for(const c of a.copied_private){const d=own.find(x=>x.name===c.name),p=pa.declarations.find(x=>x.name===c.name);check("donor:"+c.name,d.declaration===p.declaration&&d.declaration===c.declaration&&d.offset===c.selected_offset&&p.offset===c.parent_offset&&eq(H.ident(c.declaration),c.identity)&&eq(c.owner,cfg.roles.PARENT_SOURCE));}
 const rebuilt=iv.source_parts.map(p=>p.kind==="literal"?p.text:pa.declarations.find(x=>x.name===p.name).declaration).join("");
 check("whole_source_inverse",rebuilt===s&&eq(iv.source,cfg.roles.SOURCE)&&eq(iv.parent,cfg.roles.PARENT_SOURCE)&&iv.parent_unchanged===true);
 for(const p of iv.source_parts.filter(x=>x.kind==="parent_declaration"))check("inverse_donor:"+p.name,p.owner===cfg.roles.PARENT_SOURCE.git_blob&&p.offset===pa.declarations.find(x=>x.name===p.name).offset);
 let df=iv.data_adapter.old_declaration,dr=iv.data_adapter.new_declaration;
 for(const r of iv.data_adapter.ordered_replacements){check("data_occurrences:"+r.before,df.split(r.before).length-1===r.count);df=df.replaceAll(r.before,r.after);}
 for(const r of [...iv.data_adapter.ordered_replacements].reverse())dr=dr.replaceAll(r.after,r.before);
 check("data_inverse_both_ways",df===iv.data_adapter.new_declaration&&dr===iv.data_adapter.old_declaration&&own.find(x=>x.name===iv.data_adapter.new_name).declaration===df);
 let ef=iv.endpoint.old_body,er=iv.endpoint.new_body;
 for(const r of iv.endpoint.body_replacements){check("body_occurrences:"+r.before,ef.split(r.before).length-1===r.count);ef=ef.replace(r.before,r.after);}
 for(const r of [...iv.endpoint.body_replacements].reverse())er=er.replace(r.after,r.before);
 const oe=pa.declarations.at(-1),ne=own.at(-1);
 check("body_inverse_both_ways",ef===ne.body&&er===oe.body);
 check("original17",ne.binders===oe.binders&&eq(ne.args,oe.args)&&ne.arity===17);
 check("whole_parent_first",ne.type==="("+oe.type+") ∧\n    SeventeenHighEighteenKappaZeroTwelveEightSixExcludedData L W P a r u v q h p g b");
 check("inverse_types",iv.endpoint.old_type===oe.type&&iv.endpoint.new_type===ne.type&&iv.endpoint.old_binders===oe.binders&&iv.endpoint.new_binders===ne.binders);
 check("consumer_first",own.find(d=>d.name==="KappaZeroTwelveEightSixExcludedConsumerAt").body.startsWith("KappaZeroTwelveSeventeenPriorOneConsumerAt"));
 check("phase_first",own.find(d=>d.name==="KappaZeroTwelveEightSixExcludedAt").body.startsWith("KappaZeroTwelveSeventeenPriorOneAt"));
 check("parent_call_first",ne.body.startsWith("by\n  have retained := seventeen_high_eighteen_kappa_zero_twelve_seventeen_prior_one"));
 check("same_system_room",ne.body.includes("have lastA := incoming.1.1.2.2.1")&&ne.body.includes("have room := lastA.2.1")&&ne.body.endsWith("old.1.1.1 room current"));
 const rawDecl=own.find(d=>d.name==="actual_count_one_twelve_eight_six_excluded"),internal=own.find(d=>d.name==="actual_count_one_twelve_eight_six_impossible"),proof=internal.body;
 check("raw15_private19",rawDecl.arity===15&&internal.arity===19&&!rawDecl.args.includes("before"));
 for(const n of ["thirteen","zPositive","yPositive","xPositive","zRoomA","yRoomA","xRoomA","zRoomW","yRoomW"])check("room_before_map:"+n,proof.indexOf("have "+n)>=0&&proof.indexOf("have "+n)<proof.indexOf("have rZ := actual_ng_cell"));
 for(const[left,right]of [["have hZCap","have hZModes"],["rcases aYPrior with ⟨aYOrd, aYRef⟩","have aYShape"],["rcases aXPrior with ⟨aXOrd, aXRef⟩","have rYLower"],["have rYLower","have rY := actual_ng_cell"],["rcases vY with","have yPorts"],["rw [GrowingAdjacentTransition","have hZFifteen"]])check("physical_order:"+left,proof.indexOf(left)>=0&&proof.indexOf(left)<proof.indexOf(right));
 check("actual_H_contradiction",proof.includes("have hZModes : h (s - 10) = 11 ∨ h (s - 10) = 14")&&proof.includes("have hZFifteen : h (s - 10) = 15"));
 check("topics38",arg.topics.length===38);
 for(const t of arg.topics)check("argument:"+t.topic,s.slice(t.source_offset_utf16,t.source_offset_utf16+t.needle.length)===t.needle&&own.some(d=>d.name===t.declaration&&t.source_offset_utf16>=d.offset&&t.source_offset_utf16<d.offset+d.declaration.length));
 check("same_supply_arguments",eq(sup.original17,ne.args)&&eq(sup.raw15,rawDecl.args)&&eq(sup.internal19,internal.args));
 const result=own.find(d=>d.name==="KappaZeroTwelveEightSixExcludedAt").body;
 check("Qz1_10_15_retained",result.includes("q (s - 10) = 1 ∨ q (s - 10) = 10")&&result.includes("q (s - 10) = 15"));
 check("construction_pending_preserved",a.parent.peer_status==="ROOT_INDEPENDENT_50f_REVIEW_PENDING_AT_CONSTRUCTION");
 check("parent_author_join",eq(read("PARENT_RECEIPT").selected.source,cfg.roles.PARENT_SOURCE)&&eq(read("PARENT_RECEIPT").selected.api,cfg.roles.PARENT_API));
 check("ancestor_peer_join",read("ANCESTOR_PEER_RECEIPT").decision.git_blob===cfg.roles.ANCESTOR_PEER_DECISION.git_blob);
 const later=read("LATER_PARENT_PEER"),pd=read("PARENT_PEER_DECISION"),pr=read("PARENT_PEER_RECEIPT"),complete=read("PARENT_PEER_COMPLETE");
 check("later_parent_join",eq(later.parent_source,cfg.roles.PARENT_SOURCE)&&eq(pd.source,cfg.roles.PARENT_SOURCE)&&eq(pr.complete,cfg.roles.PARENT_PEER_COMPLETE)&&eq(pr.decision,cfg.roles.PARENT_PEER_DECISION)&&pd.passed===149&&pd.total===149);
 check("parent_peer_members6",complete.members.length===6);
 for(const m of complete.members)check("parent_peer_member:"+m.path,eq(H.ident(m.body),m.identity));
 check("parent_count_semantics",later.count_semantics.parent_terminal_subset===402&&later.count_semantics.parent_recursive===5&&later.count_semantics.parent_constructor===1&&later.count_semantics.parent_ending_rfl_blocks===407&&later.count_semantics.parent_complete_definition_assertions===408&&later.count_semantics.parent_axiom_print_commands===1103);
 check("source_first",hist.events.some(x=>x.kind==="source_first_publication"&&eq(x.source,cfg.roles.SOURCE)));
 check("contribution",sup.contribution.includes("Root requested")&&arg.contribution===sup.contribution);
 check("no_unsupported_escape",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(plain));
 for(const[k,o]of [["API",a],["INVERSE",iv],["SUPPLY",sup],["ARGUMENT",arg],["HISTORY",hist],["LATER_PARENT_PEER",later]])for(const x of ["native","lean","host","provider","ref","branch","enumeration"])check("zero:"+k+"/"+x,Object.prototype.hasOwnProperty.call(o.execution,x)&&o.execution[x]===0);
 return{schema:"p196-kappa-zero-twelve-eight-six-source-report-v1",status:rows.every(r=>r.passed)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED",passed:rows.filter(r=>r.passed).length,total:rows.length,failed:rows.filter(r=>!r.passed),checks:rows,selection:{source:cfg.roles.SOURCE,public:cfg.roles.PUBLIC,full:cfg.roles.FULL,api:cfg.roles.API,inverse:cfg.roles.INVERSE},counts:a.counts,argument_topics:38,scope:"JavaScript source/API/identity/inverse/audit comparisons only. No Lean elaboration, omega execution, native test or scalar enumeration.",execution:{native:0,lean:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
}