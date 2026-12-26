function review(F,S,Core,H,D,Readbacks){
 const checks=[];const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const name="RootEightPhaseFortyThreeTwoOpeningRefinement.lean",s=F[name],deps=JSON.parse(F["supplier_bindings.json"]),api=JSON.parse(F["api_contracts.json"]);
 ok("exact frozen c1c05 source",H.sha256(s)==="c1c05c170776ade231bb15ee7afbe0eae86839f12e7e5a9e00fdb2ad15c4a653");
 ok("exact8043B source",H.utf8(s).length===8043);
 ok("source Git identity",H.gitBlobOfText(s,H.utf8)==="cd022c1dd5d1670e40bc8ae5bdd3dbd8f3534129");
 ok("twelve full supplier sources",Object.keys(S).length===12&&deps.length===12);
 for(const d of deps){
  const t=S[d.module];
  ok(d.module+" fullSHA",H.sha256(t)===d.source_sha256);
  ok(d.module+" fullsize",H.utf8(t).length===d.bytes);
  ok(d.module+" Gitblob",H.gitBlobOfText(t,H.utf8)===d.source_git_blob);
  if(d.authority==="accepted607"){
   ok(d.module+" exact unchanged605 tuple",JSON.stringify(Core.pairs.find(x=>x.module===d.module))===JSON.stringify(d.accepted607_tuple));
   ok(d.module+" accepted source identity",d.accepted607_tuple.source_sha256===d.source_sha256);
  }else{
   ok(d.module+" pending parent accurately labelled",d.authority==="SOURCE_ONLY_STATIC_PEER_PASS_NATIVE_PENDING"&&d.accepted607_tuple===null);
  }
 }
 ok("eleven adopted accepted suppliers",deps.filter(x=>x.authority==="accepted607").length===11);
 ok("twenty-one complete APIs",api.length===21);
 for(const a of api){
  const t=S[a.module],match=new RegExp("^(?:private )?(?:theorem|def|abbrev)\\s+"+a.name+"\\b","m").exec(t);
  ok(a.name+" exact source substring",!!match&&t.slice(match.index,match.index+a.text.length)===a.text);
  ok(a.name+" text hash",H.sha256(a.text)===a.sha256);
  ok(a.name+" exact definingSHA",H.sha256(t)===a.source_sha256);
  ok(a.name+" contains complete declaration",a.text.startsWith(D(t,a.name,["header","supplier_header"].includes(a.kind)?"header":"body")));
 }
 const headers=JSON.parse(F["complete_headers.json"]),defs=JSON.parse(F["complete_definitions.json"]),reg=JSON.parse(F["registry.json"]);
 ok("five whole new bodies",headers.length===5&&[...s.matchAll(/^(?:private )?theorem /gm)].length===5);
 for(const x of headers){const n=x.name.split(".").at(-1);ok(n+" complete header",D(s,n)===x.header);ok(n+" private status",D(s,n).startsWith("private ")===x.private);}
 ok("three complete new definitions",defs.length===3);
 for(const x of defs){const n=x.name.split(".").at(-1);ok(n+" definition",x.text.startsWith(D(s,n,"body"))&&s.includes(x.text));}
 ok("three public endpoints",reg.endpoints.length===3&&[...s.matchAll(/^#print axioms /gm)].length===3);
 for(const x of reg.endpoints){const n=x.name.split(".").at(-1);ok(n+" registry",x.header===D(s,n)&&!x.private&&s.includes("#print axioms "+n));}
 ok("registry exact source",reg.source_sha256===H.sha256(s));
 const mf=JSON.parse(F["manifest.json"]);
 for(const x of mf.files){ok(x.path+" manifestSHA",H.sha256(F[x.path])===x.sha256);ok(x.path+" manifestbytes",H.utf8(F[x.path]).length===x.bytes);}
 for(const x of Readbacks){ok(x.path+" actualGitreadback",x.pass);ok(x.path+" current local body",H.sha256(F[x.path])===x.sha256&&H.utf8(F[x.path]).length===x.bytes);}
 ok("all12 actual author files",Readbacks.length===12&&Object.keys(F).length===12);
 ok("only correct direct imports",JSON.stringify([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSources","P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation"]));
 ok("explicit bounded namespace",s.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ok("all old resource guards",s.includes("maxHeartbeats 4000000")&&s.includes("maxRecDepth 10000")&&s.includes("autoImplicit false")&&s.includes("Elab.async false"));
 ok("no placeholder or eval",!/\b(?:sorry|admit)\b|^axiom |^#eval /m.test(s));
 const scalar=D(s,"opening_scalar","body");
 ok("isolated scalar context",!scalar.includes("List")&&!scalar.includes("ReturningLeftCap"));
 ok("true actual quotient",D(s,"opening_scalar").includes("(hr : r=(m+u)/10)"));
 ok("true residual head",D(s,"opening_scalar").includes("(hw : w=m%10+4+r)"));
 ok("actual W reverse reset",D(s,"opening_scalar").includes("(hreset : (w+q)/10=0)"));
 ok("staged m bounds",scalar.includes("have hm9 : m≤9")&&scalar.includes("have hm5 : m≤5"));
 ok("staged quotient zero",scalar.includes("have hr0 : r=0"));
 const rows=D(s,"TwoOpeningRows","body");
 ok("six actual row alternatives",[...rows.matchAll(/\(l=/g)].length===6);
 ok("only terminal row forces q0",rows.includes("(l=2 ∧ t=1 ∧ m=5 ∧ w=9 ∧ q=0)"));
 const raw=D(s,"two_following_opening_complete","body");
 ok("full source saved and returned",raw.includes("have hsave := hsource")&&raw.includes("refine ⟨hsave,?_⟩"));
 ok("three genuine nonempty cuts",raw.includes("hLne rfl")&&raw.includes("hMne rfl")&&raw.includes("hWne rfl"));
 ok("all three bounded tails actual",raw.includes("hL x (List.mem_cons_of_mem l hx)")&&raw.includes("hM x (List.mem_cons_of_mem m hx)")&&raw.includes("hW x (List.mem_cons_of_mem w hx)"));
 ok("all reverse bounds use exact membership",[...raw.matchAll(/List\.mem_reverse\.mp hx/g)].length===3);
 ok("actual aligned L00",raw.includes("hMword.trans (aligned_cons l P 0 0)"));
 ok("actual residual head extracted",raw.includes("congrArg (fun X : List Nat => X.headD 0) hmap")&&raw.includes("twoFollowingResidual,digits,Nat.add_zero"));
 ok("old full length witnesses retained",raw.includes("hmap,hlenMW,hlenLW⟩ := hsource"));
 ok("folded M rewritten at result",raw.includes("List.tail_cons,←hMword,"));
 const pp=S["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSources"];
 const fullResidual=D(pp,"twoFollowingResidual","body");
 ok("parent residual low0 terminal8",fullResidual.includes("digits M 0++[8+exitCarry M 0]"));
 ok("parent residual reverse0 high4",fullResidual.includes("(4+exitCarry M.reverse 0)::"));
 ok("parent retains full W++16",D(pp,"TwoFollowingSources","body").includes("twoFollowingResidual M=W++[16]"));
 const phy=D(s,"returning_phase43_two_opening_refined","body");
 ok("one original actual witness",phy.includes("have hactual := hprior.2.2.2.2.2"));
 ok("same L/U exact raw call",phy.includes("two_following_opening_complete (2::L) U hFollow hLfour"));
 ok("same early rows used",phy.includes("(exitCarry N.reverse 0) (L.headD 0) hRows hLtwo"));
 ok("same phase43 and45 transport",phy.includes("[h43,h45,List.tail_cons]"));
 ok("same phase41 C transport",phy.includes("[h41,List.tail_cons] using hCgood"));
 ok("all six prior predicates returned",phy.includes("⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,\n    hprior.2.2.2.2.1,hprior.2.2.2.2.2,hports,hphysical⟩"));
 ok("new trace includes complete parent actual trace",D(s,"TwoOpeningRefinedTrace","body").includes("FortySevenPortTrace Q ∧ TwoActualTrace Q ∧"));
 const last=D(s,"returning_phase12_two_second9_two_opening_refined","body");
 ok("original phase12 terminal2",last.includes("(hrow12 : Q 12=P++[2])"));
 ok("original phase33 second9",last.includes("(h9 : (Q 33).tail.headD 0=9)"));
 ok("actual K2 explicit",last.includes("(hk2 : (Q 43).tail.headD 0=2)"));
 ok("complete previous continuation preserved",last.includes("SecondNineContinuationTrace Q ∧ TwoOpeningRefinedTrace Q"));
 ok("parent independent peer exact",H.sha256(F["pending_parent_root_peer.json"])==="971f86abbdca65aef577d6671097339cee42272581e1d8731ac00b5523619363");
 return {schema:"p196-independent-source-data-review/v1",status:"PASS",check_count:checks.length,checks,source_sha256:H.sha256(s),compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,scalar_enumeration:0};
}
