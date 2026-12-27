function rightSpine(s){
  function outer(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(!d){end=i;break;}}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
  function topAt(s,ch){let p=0,b=0,k=0;for(let i=0;i<s.length;i++){const c=s[i];if(c==="(")p++;else if(c===")")p--;else if(c==="[")b++;else if(c==="]")b--;else if(c==="{")k++;else if(c==="}")k--;else if(c===ch&&!p&&!b&&!k)return i;}return -1;}
  function existsBinders(s){const result=[];s=s.trim();if(s[0]!=="("){const a=s.indexOf(":");if(a<0)throw Error("exists type");return s.slice(0,a).trim().split(/\s+/).map(name=>({kind:"witness",name,type:s.slice(a+1).trim()}));}let d=0,start;for(let i=0;i<s.length;i++){if(s[i]==="("){if(!d)start=i+1;d++;}else if(s[i]===")"){d--;if(!d){const z=s.slice(start,i),a=z.indexOf(":");if(a<0)throw Error("exists group");for(const name of z.slice(0,a).trim().split(/\s+/))result.push({kind:"witness",name,type:z.slice(a+1).trim()});}}}return result;}
  s=outer(s);
  if(s.startsWith("∃ ")){const c=topAt(s,",");if(c<0)throw Error("exists comma");return [...existsBinders(s.slice(2,c)),...rightSpine(s.slice(c+1))];}
  const c=topAt(s,"∧");if(c<0)return[{kind:"fact",type:s}];
  return [{kind:"fact",type:s.slice(0,c).trim()},...rightSpine(s.slice(c+1))];
}

"use strict";
function verifyActual260Independent(input) {
  const A=JSON.parse(input.author_input.raw),U=Function(A.utility.body+";return P196RawDataBytes;")();
  const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error("FAIL: "+name);};
  const idok=(s,r)=>eq(id(s),r),ident=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});
  const count=(s,t)=>s.split(t).length-1,norm=s=>s.replace(/\s+/g," ").trim(),imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  function header(s,name){const mark="theorem "+name+"\n",start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0||count(s,mark)!==1)throw Error("header "+name);return s.slice(start,end);}
  function parts(h){let p=0,b=0;for(let i=h.indexOf("\n");i<h.length;i++){const c=h[i];if(c==="(")p++;else if(c===")")p--;else if(c==="[")b++;else if(c==="]")b--;else if(c===":"&&!p&&!b)return{caller:h.slice(h.indexOf("\n"),i),result:h.slice(i+1)};}throw Error("caller boundary");}
  function binders(s){const out=[];let d=0,start;for(let i=0;i<s.length;i++){if(s[i]==="("){if(!d)start=i+1;d++;}else if(s[i]===")"){d--;if(!d){const g=s.slice(start,i),a=g.indexOf(":");if(a<0)throw Error("binder type");for(const name of g.slice(0,a).trim().split(/\s+/))out.push({name,type:g.slice(a+1).trim()});}}}if(d)throw Error("binder balance");return out;}
  function tuple(s,prefix){const ls=s.split("\n").filter(l=>l.trim().startsWith(prefix));if(ls.length!==1)throw Error("tuple "+prefix);return ls[0].slice(ls[0].indexOf("⟨")+1,ls[0].lastIndexOf("⟩")).split(",").map(x=>x.trim());}
  function apply(s,t,reverse=false){const a=reverse?t.new:t.old,b=reverse?t.old:t.new;if(s.slice(t.position,t.position+a.length)!==a)throw Error("span mismatch");return s.slice(0,t.position)+b+s.slice(t.position+a.length);}
  function codeOnly(s){let out="",d=0,line=false,str=false,esc=false;for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;continue;}if(d){if(c==="/"&&n==="-"){d++;out+="  ";i++;}else if(c==="-"&&n==="/"){d--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(str){out+=" ";if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}if(c==='"'){str=true;out+=" ";}else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){d=1;out+="  ";i++;}else out+=c;}if(d||str)throw Error("unclosed source comment/string");return out;}
  function allPublic(s){return [...codeOnly(s).matchAll(/^theorem\s+\S+[\s\S]*? := by/gm)].map(m=>m[0]);}
  ck("complete independent source-input schema",input.schema==="p196-actual260-independent-source-input-v1");
  for(const key of ["author_index","author_input","author_verifier","author_checks"])ck("exact whole "+key,idok(input[key].raw,input[key].identity));
  ck("selected complete author index",input.author_index.identity.computed_git_blob==="16ad7a03f079892e0fa94b38e8c72b35017b9887");
  ck("selected complete author input",input.author_input.identity.computed_git_blob==="504caa5025898095cd17b70660df1b1141c47070");
  ck("author436 exact-once reproduction",input.author_reproduction.status==="PASS_EXACT_ONCE"&&input.author_reproduction.check_count===436&&input.author_reproduction.failed_count===0&&eq(input.author_reproduction.identity,input.author_checks.identity));
  ck("literal byte utility",idok(A.utility.body,A.utility.identity)&&A.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const files=new Map(A.files.map(f=>[f.kind,f])),modules=new Map(A.sources.map(s=>[s.module,s])),hashes=new Map(A.sources.map(s=>[s.computed_git_blob,s]));
  ck("complete distinct seven packet files",A.files.length===7&&files.size===7&&new Set(A.files.map(x=>x.path)).size===7);
  for(const f of A.files)ck("exact selected file "+f.kind,idok(f.body,ident(f)));
  ck("sixty distinct selected source modules",A.sources.length===60&&modules.size===60&&hashes.size===60);
  for(const s of A.sources){ck("complete body "+s.module,idok(s.body,ident(s)));ck("literal imports "+s.module,eq(imports(s.body),s.imports));}
  const api=JSON.parse(files.get("api").body),ty=JSON.parse(files.get("types").body),cl=JSON.parse(files.get("closure").body),inv=JSON.parse(A.inverse.body),idx=JSON.parse(input.author_index.raw);
  const s=files.get("source").body,par=hashes.get("31c3a5d0ac6c22444d3423cbc4feba336018d4fc").body,audit=files.get("audit").body,prep=files.get("private_preparation").body;
  ck("source and audit exact identities",files.get("source").computed_git_blob==="1ae8fe8f27a509ce19ee44650ca6d1bda3c43083"&&files.get("audit").computed_git_blob==="5760b9b9d3c3e5ce8201e377a4bb28c5de32e8f7");
  const name="original88_retained_oldest_growing_first_bit_zero",pname="original88_retained_oldest_growing_seven_profile",h=header(s,name),ph=header(par,pname),hp=parts(h),pp=parts(ph);
  const args=binders(hp.caller),expectedArgs=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
  ck("literal unchanged full18 caller",hp.caller===pp.caller&&eq(args.map(x=>x.name),expectedArgs));
  ck("exact complete public headers",h===api.target.full_header&&h===ty.full_header&&ph===ty.parent_full_header);
  ck("full imported example is exact entire statement",count(audit,h.replace(/^theorem\s+\S+/,"example")+" := by")===1&&ty.full_imported_header===h.replace(/^theorem\s+\S+/,"example"));
  ck("audit applies all18 arguments in exact order",norm(audit).includes(norm("exact @"+api.target.endpoint+" "+expectedArgs.join(" "))));
  ck("audit imports selected module and prints endpoint axioms",eq(imports(audit),[api.target.module])&&audit.includes("#print axioms "+api.target.endpoint));
  ck("one new endpoint and two private preparations",allPublic(s).length===1&&(codeOnly(s).match(/^private theorem /gm)||[]).length===2);
  ck("no unsupported proof escapes",!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(codeOnly(s)));
  ck("new source exact two imports",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingSevenProfile","P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible"]));
  ck("all source options preserved from parent",eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...par.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
  const b=s.slice(s.indexOf(h)+h.length+" := by\n".length,s.indexOf("\n#print axioms",s.indexOf(h))),pb=par.slice(par.indexOf(ph)+ph.length+" := by\n".length,par.indexOf("\n#print axioms",par.indexOf(ph)));
  const returned=tuple(b,"exact ⟨hPrior"),prior=tuple(pb,"exact ⟨hPrior"),extracted=tuple(b,"obtain ⟨d,");
  ck("exact complete old234 constructor prefix",prior.length===234&&returned.length===263&&eq(returned.slice(0,234),prior));
  ck("exact selected231 extraction",extracted.length===231&&eq(extracted,prior.slice(3)));
  ck("three outer parent bundles literal",eq(returned.slice(0,3),["hPrior","hAge","hFirst"])&&b.includes("obtain ⟨hPrior, hAge, hFirst, hSelected⟩ := hAll"));
  const selmark="\n    (∃ d : Nat → Nat,",old=rightSpine(ph.slice(ph.lastIndexOf(selmark))),now=rightSpine(h.slice(h.lastIndexOf(selmark)));
  ck("complete selected231-to260 proposition prefix",old.length===231&&now.length===260&&eq(now.slice(0,231),old));
  ck("all27 old witnesses retained and exactly8 added",old.filter(x=>x.kind==="witness").length===27&&now.filter(x=>x.kind==="witness").length===35);
  const prop=name=>old[extracted.indexOf(name)]?.type;
  ck("retained actual late bound used internally",prop("hRetained158")==="110 ≤ t"&&b.includes("canonical_four_older_rows t S s hRetained158 hSLarge hsCan"));
  ck("same canonical s at t-25 retained",prop("hsCan")==="Canonical (orbit 196 (t-25)) s S");
  ck("retained22 width discharges generic room",prop("hSLarge")==="22 ≤ S");
  for(const bit of ["sa","sb","sc"])ck("actual retained bit "+bit,prop("h"+bit)===bit+" ≤ 1");
  ck("same physical coefficient list supplies four projections",prop("hSCoefficients").replace(/\s/g,"")==="[columnSum s S 0,columnSum s S 1,columnSum s S 2,columnSum s S 3,columnSum s S 4,columnSum s S 5,columnSum s S 6] = [10,4+9*sa,6+9*sb,6+9*sc,4+9*sd,7+9*se,8+9*sf]".replace(/\s/g,""));
  const expectedExtension=[];
  for(let k=1;k<=4;k++)expectedExtension.push({kind:"witness",name:"s"+k,type:"Nat → Nat"},{kind:"witness",name:"S"+k,type:"Nat"});
  for(let k=1;k<=4;k++){const row="s"+k,w="S"+k,prev=k===1?"s":"s"+(k-1),pw=k===1?"S":"S"+(k-1);
    for(const type of ["Canonical (orbit 196 (t-"+(25+k)+")) "+row+" "+w,"Admissible "+w+" (columnSum "+row+" "+w+")","nextWidth (columnSum "+row+" "+w+") "+w+" = "+pw,"(∀ j, j < "+pw+" → nextColumns (columnSum "+row+" "+w+") "+w+" j = columnSum "+prev+" "+pw+" j)",(22-k)+" ≤ "+w])expectedExtension.push({kind:"fact",type});
  }expectedExtension.push({kind:"fact",type:"sa = 0"});
  ck("exact eight witnesses and twenty-one appended propositions",eq(now.slice(231),expectedExtension));
  for(let k=1;k<=4;k++){const age=25+k,priorAge=age-1,row="s"+k,w="S"+k,prev=k===1?"s":"s"+(k-1),pw=k===1?"S":"S"+(k-1);
    ck("truncation-safe actual time"+k,s.includes("have hTime"+k+" : (t-"+age+")+1 = t-"+priorAge+" := by omega"));
    ck("accepted orbit_add constructs actual step"+k,s.includes("(LychrelCertificates.orbit_add 196 (t-"+age+") 1).symm")&&s.includes("simpa only [hTime"+k+"] using h"));
    ck("canonical predecessor exists for positive actual orbit"+k,s.includes("canonical_step_pair_predecessor (orbit 196 (t-"+age+")) "+prev+" "+pw)&&s.includes("(DecimalDigits.orbit_positive 196 (by decide) (t-"+age+")) hNext"+k));
    ck("full target domain and equality direction"+k,norm(s).includes(norm("have hs"+k+"Join : ∀ j, j < "+pw+" → nextColumns (columnSum "+row+" "+w+") "+w+" j = columnSum "+prev+" "+pw+" j := by intro j hj exact (hs"+k+"Back j hj).symm")));
    ck("one-step width loss at most one"+k,norm(s).includes(norm("have hS"+k+"Large : "+(22-k)+" ≤ "+w+" := by have hWidth := hs"+k+"Width unfold nextWidth at hWidth split at hWidth <;> omega")));
  }
  ck("four actual predecessor constructions only",count(s,"canonical_step_pair_predecessor (orbit 196")===4);
  const f=hashes.get("8a865176625283648a8a20dd2411ed77670eb0a2").body;
  const declarations=[
    "theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b",
    "theorem canonical_exists (n : Nat) (hn : 0 < n) :\n    ∃ d L, Canonical n d L",
    "theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)",
    "theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L",
    "theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) :\n    0 < Lychrel196.orbit n k",
    "def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"
  ];
  for(const d of declarations)ck("exact reused Foundation interface "+d.split("\n")[0],f.includes(d));
  ck("canonical existence and pair-sum uniqueness remain actual",s.includes("DecimalDigits.canonical_exists n hn")&&s.includes("FoldedDecimal.representation_next")&&s.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums")&&s.includes("(hsame i hi).trans (hrep i hi)"));
  ck("full29 supplier source and audit literal",idok(A.supplier.source.body,A.supplier.source.identity)&&idok(A.supplier.audit.body,A.supplier.audit.identity)&&A.supplier.source.identity.computed_git_blob==="6d25960d5dbb6ad6a9c9f6daa54f65a44ccb5029"&&A.supplier.audit.identity.computed_git_blob==="d97ceaeb8acc3699a616d629ba23e822c2d46308");
  ck("full29 header contains all physical caller conditions",A.supplier.source.body.includes(ty.generic_full29_header+" := by")&&binders(parts(ty.generic_full29_header).caller).length===29);
  const call="(columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2) (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S sb hs4Adm hs3Adm hs2Adm hs1Adm hs4Width hs3Width hs2Width hs1Width hs4Join hs3Join hs2Join hs1Join (by omega) hsb hHead0 hSecond hHead2 hFourth";
  ck("single full29 physical application in oldest-to-newest order",count(b,".four_incoming_ten_thirteen_low_fourth_impossible")===1&&norm(b).includes(norm(call)));
  ck("first bit established without assuming it",b.includes("by_cases hZero : sa = 0")&&b.includes("have hOne : sa = 1 := by omega")&&b.includes("have hSecond : columnSum s S 1 = 13 := by omega")&&b.includes("have hFourth : columnSum s S 3 ≤ 16 := by omega"));
  ck("derived target10/13 and third bit use same s",["hHead0 : columnSum s S 0 = 10","hHead1 : columnSum s S 1 = 4+9*sa","hHead2 : columnSum s S 2 = 6+9*sb","hHead3 : columnSum s S 3 = 6+9*sc"].every(t=>b.includes(t)));
  ck("all four coefficient projections are literal",Array.from({length:4},(_,j)=>"congrArg (fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients").every(t=>b.includes(t)));
  ck("whole inverse exact",idok(A.inverse.body,A.inverse.identity)&&A.inverse.identity.computed_git_blob==="62c72cbd830510af567f1643a88157dd92f7c4bd");
  ck("inverse category counts",eq(inv.counts,{complete_creation_pairs:7,complete_dependency_overlay_pairs:2,total_complete_pairs:9,header_and_constructor_transforms:4,overlay_positioned_transforms:2,literal_copy_correspondences:3}));
  for(const p of inv.creation_pairs){ck("creation identity "+p.kind,idok(p.before,p.before_identity)&&idok(p.after,p.after_identity));ck("creation matches whole selected file "+p.kind,p.before===""&&p.origin===""&&A.files.some(f=>f.path===p.path&&f.body===p.after));}
  for(const t of inv.transforms){ck("forward positioned transform "+t.name,apply(t.before,t)===t.after);ck("inverse positioned transform "+t.name,apply(t.after,t,true)===t.before);}
  ck("header transforms bound actual parent/source/audit",inv.transforms[0].before===ph&&inv.transforms[1].after===h&&inv.transforms[2].after===ty.full_imported_header&&b.includes(inv.transforms[3].after));
  for(let k=0;k<inv.literal_copies.length;k++){const c=inv.literal_copies[k],target=k===0?prep:s;ck("whole helper donor identity"+k,idok(c.donor_source,c.donor_identity));ck("literal helper copy positions"+k,c.donor_source.slice(c.donor_start,c.donor_start+c.text.length)===c.text&&target.slice(c.target_start,c.target_start+c.text.length)===c.text);}
  ck("canonical helper provenance is selected actual214",inv.literal_copies[0].donor_identity.computed_git_blob==="c8ab2eafab23493f93be019a4c9ab0b71024927b");
  ck("unchanged full parent source",idok(inv.unchanged_parent.source,inv.unchanged_parent.identity)&&inv.unchanged_parent.source===par);
  const oldPins=["589138f6bfd6b49db5005b1d2b7c91c8bf20bb21","aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"],newPins=["8cc6e7dfcddb5c8533a8f54c7543486291f64aed","0764ab529d7f04721c5b10f4c234f387e6c7ee31"];
  for(let k=0;k<2;k++){const o=inv.source_selection_overlays[k];ck("whole overlay identities"+k,idok(o.before,o.before_identity)&&idok(o.after,o.after_identity)&&o.before_identity.computed_git_blob===oldPins[k]&&o.after_identity.computed_git_blob===newPins[k]);ck("overlay forward and inverse"+k,apply(o.before,o)===o.after&&apply(o.after,o,true)===o.before);ck("overlay public statements and imports unchanged"+k,eq(allPublic(o.before),allPublic(o.after))&&eq(imports(o.before),imports(o.after)));ck("one effective source per overlay module"+k,modules.get(o.module).body===o.after&&!hashes.has(oldPins[k]));ck("overlay qualification not a native admission"+k,o.qualification.includes("does not confer native credit"));}
  const edge=A.sources.flatMap(x=>x.imports.filter(m=>m!=="Std").map(m=>({from:x.module,to:m}))),order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));
  ck("exact sixty-node ninety-one-edge source graph",cl.project_nodes===60&&cl.project_edges===91&&eq(edge,cl.edges)&&edge.length===91&&cl.nodes.length===60);
  ck("complete acyclic topological build order",order.size===60&&edge.every(e=>modules.has(e.to)&&order.get(e.to)<order.get(e.from)));
  ck("closure nodes identify every whole selected body",cl.nodes.every(n=>eq(ident(n),ident(modules.get(n.module)))&&eq(n.imports,modules.get(n.module).imports)));
  ck("effective repairs explicitly represented",cl.source_selection_overlays.length===2&&cl.source_selection_overlays.every((o,k)=>o.historical.computed_git_blob===oldPins[k]&&o.selected.computed_git_blob===newPins[k]));
  ck("historical parent packets untouched",cl.parent_snapshots_remain_immutable===true&&cl.parent_packet==="02bd41daf7d8b5d4fdd9fc8188e237519273a4f5");
  ck("N3 repair record exact and source-only",idok(A.supplier.n3_packet.body,A.supplier.n3_packet.identity)&&A.supplier.n3_packet.identity.computed_git_blob==="df03060626d892f6c859e0225c850b5580f1fc90"&&JSON.parse(A.supplier.n3_packet.body).compiler_success_claimed===false);
  ck("all public scope records agree",eq(api.scope,{new_modules:1,full_endpoints:1,explicit_arguments:18})&&eq(idx.scope,api.scope)&&api.retention.old_selected_terms===231&&api.retention.total_selected_terms===260&&api.retention.total_witnesses===35&&api.retention.new_caller_premises===0);
  ck("no current native/runtime/base authority",api.native===null&&api.runtime===null&&api.base_commit===null&&cl.native===null&&cl.runtime_context===null&&cl.base_commit===null&&idx.native===null&&idx.runtime===null&&idx.base_commit===null);
  ck("authorship disclosed without supplier self-peer",input.authorship.consumer_author==="current_gaps"&&input.authorship.reviewer==="strip_states_review"&&input.authorship.reviewer_authored_generic_supplier===true&&input.authorship.generic_reproof_or_independent_supplier_claim===false);
  return {schema:"p196-actual260-independent-checks-v1",status:"PASS_SOURCE_REVIEW_ONLY",check_count:checks.length,failed_count:0,scope:{modules:1,endpoints:1,arguments:18},retention:{selected_before:231,selected_after:260,witnesses_before:27,witnesses_after:35},source:ident(files.get("source")),audit:ident(files.get("audit")),checks,qualification:"Complete source/API/physical canonical construction and exact dependency selection review. No Lean execution or native acceptance. Reviewer authored the imported full29 supplier and reviewed only its composition here; parent231 and effective supplier native qualifications remain explicit."};
}
