(function checkSource(I,U){
 const checks=[];const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(text,p)=>{const h=U.pin(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1??p.git_blob);};
 function rawType(s,n){const marker="theorem "+n;const a=s.indexOf(marker);return a<0?null:s.slice(a+marker.length,s.indexOf(":=",a));}
 function args(raw){
  const out=[];let depth=0,start=-1;
  for(let i=0;i<raw.length;i++){const c=raw[i];if(c==="("){if(depth===0)start=i;depth++;}
   else if(c===")"){depth--;if(depth===0){const h=raw.slice(start+1,i);out.push(...h.slice(0,h.indexOf(":")).trim().split(/\s+/));}}
   else if(c===":"&&depth===0)break;
  }return out;
 }
 function balanced(raw){const st=[];for(const c of raw){if(c==="("||c==="[")st.push(c);else if(c===")"||c==="]"){if(st.pop()!==(c===")"?"(":"["))return false;}}return st.length===0;}
 check("source exact immutable pin",pinEq(I.source,I.source_pin));
 check("audit exact immutable pin",pinEq(I.audit,I.audit_pin));
 check("whole source reconstructs from exact assembly",I.source===I.assembly.header+I.assembly.donors.map(x=>x.text).join("")+I.assembly.publics.join("")+I.assembly.footer);
 check("full two public declarations",(I.source.match(/^theorem /gm)||[]).length===2);
 check("exact ten reused private declarations",(I.source.match(/^private (?:theorem|def) /gm)||[]).length===10&&I.assembly.donors.length===10);
 check("no admitted or opaque replacements",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(I.source+I.audit)&&!/^axiom /m.test(I.source));
 check("new proof blocks do not select a width by subst",!/\bsubst\b/.test(I.assembly.publics.join("")));
 const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ElevenSixEightAffineIncomingProfile","P196.Actual196NongrowthAdjacency.FiveThirteenThreeAffineIncomingProfile"];
 check("four exact direct imports",eq([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),expectedImports));
 check("audit imports only the current module",eq([...I.audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 for(const d of I.assembly.donors){
  const origin=I.donor_sources.find(x=>x.text.includes(d.text));
  check("literal accepted donor body: "+d.name,!!origin&&I.source.split(d.text).length===2);
  check("donor source identity: "+d.name,!!origin&&pinEq(origin.text,origin.pin));
 }
 for(const p of I.donor_sources){
  const a=JSON.parse(p.acceptance_text),m=a.accepted.find(x=>x.module===p.module);
  check("saved donor acceptance exact: "+p.module,pinEq(p.acceptance_text,p.acceptance_pin));
  check("accepted donor source equality: "+p.module,!!m&&m.source_bytes===p.pin.bytes&&m.source_sha256===p.pin.sha256);
  check("three saved donor stages: "+p.module,!!m&&m.stage_receipts.length===3&&m.stage_receipts.every(x=>x.status==="PASS"));
 }
 for(const n of I.api.endpoints){
  const rt=rawType(I.source,n),fqn=I.module+"."+n;
  check("literal full source type: "+n,rt===I.api.raw_types[n]);
  check("literal full audit type: "+n,I.audit.includes("example"+rt+":="));
  check("balanced whole type: "+n,balanced(rt));
  check("complete caller names: "+n,eq(args(rt),I.api.callers[n]));
  check("direct full caller audit term: "+n,I.audit.includes(fqn+" "+I.api.callers[n].join(" ")+"\n"));
  check("source axiom inspection declaration: "+n,I.source.includes("#print axioms "+fqn+"\n"));
  check("audit axiom inspection declaration: "+n,I.audit.includes("#print axioms "+fqn+"\n"));
 }
 check("full caller partition is nine and thirteen",eq(I.api.endpoints.map(n=>I.api.callers[n].length),[9,13]));
 check("full raw type byte partition is 209 and 261",eq(I.api.endpoints.map(n=>U.pin(I.api.raw_types[n]).bytes),[209,261]));
 check("full trimmed type byte partition is 203 and 255",eq(I.api.endpoints.map(n=>U.pin(I.api.raw_types[n].trim()).bytes),[203,255]));
 for(const [name,p] of Object.entries(I.providers)){
  check("public provider source exact: "+name,pinEq(p.source,p.pin));
  check("public provider whole raw type exact: "+name,rawType(p.source,p.endpoint)===p.raw_type);
  check("public provider complete caller names: "+name,eq(args(p.raw_type),p.arguments));
  check("public provider type delimiters balanced: "+name,balanced(p.raw_type));
 }
 const G=I.providers.Global,g=JSON.parse(G.acceptance_text),gm=g.modules.find(x=>x.module===G.module);
 check("Global caller is exactly five arguments",eq(args(G.raw_type),["t","d","W","hc","hzero"]));
 check("Global has no positive-time premise",!G.raw_type.slice(0,G.raw_type.indexOf(" :\n")).includes("0 < t")&&!G.arguments.some(x=>/^h[kta]/.test(x)));
 check("Global positive-second restriction literal",G.raw_type.includes("0 < columnSum d W 1 →\n        columnSum d W 1 ≤ columnSum d W 2 + 2"));
 check("Global saved intake exact",pinEq(G.acceptance_text,G.acceptance_origin));
 check("Global original source pin exact",!!gm&&gm.source.bytes===G.pin.bytes&&gm.source.sha256===G.pin.sha256&&gm.source.git_blob===G.pin.git_blob_sha1);
 check("Global intake accepted with zero failures",g.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&g.checks_failed===0&&g.blockers.length===0);
 check("Global remains existing original closure",G.existing_original_closure===true);
 const E=I.providers.Eleven,e=JSON.parse(E.acceptance_text),em=e.accepted.find(x=>x.module===E.module);
 check("new FOUR saved result exact",pinEq(E.acceptance_text,E.acceptance_origin));
 check("new FOUR actual 429 checks pass",e.checks_passed===429&&e.checks_failed===0&&e.blockers.length===0);
 check("new FOUR exact four endpoints and twelve stages",e.accepted_module_count===4&&e.accepted_endpoint_count===4&&e.native_stage_count===12);
 check("Eleven accepted source exact",!!em&&em.source_bytes===E.pin.bytes&&em.source_sha256===E.pin.sha256);
 check("Eleven three actual saved stages pass",!!em&&em.stage_receipts.length===3&&em.stage_receipts.every(x=>x.status==="PASS"));
 check("Eleven full public endpoint is accepted",!!em&&eq(em.endpoints,[E.module+"."+E.endpoint]));
 check("Eleven portable object not inferred from source",E.portable_object_custody_verified_by_this_packet===false);
 const F=I.providers.FiveThirteen,f=JSON.parse(F.genuine_report_text);
 check("FiveThirteen genuine report exact",pinEq(F.genuine_report_text,F.genuine_report_origin));
 check("FiveThirteen genuine report binds actual source",f.reviewed_commit===F.source_origin.commit&&pinEq(F.source,f.source));
 check("FiveThirteen current genuine source pass",f.status==="SOURCE_API_PASS_NATIVE_PENDING"&&f.checks_failed===0&&f.blockers.length===0);
 check("FiveThirteen pending native dependency explicit",F.native_accepted===false&&f.native_acceptance===false);
 const a=I.assembly.publics[0],b=I.assembly.publics[1];
 check("obstruction requires positive actual time",I.api.raw_types[I.api.endpoints[0]].includes("(hk : 0 < k)"));
 check("obstruction uses supplied width at least five",I.api.raw_types[I.api.endpoints[0]].includes("(hW : 5 ≤ W)"));
 check("obstruction retains all three exact prefix inputs",["0 = 2","1 = 16","2 = 11"].every(x=>I.api.raw_types[I.api.endpoints[0]].includes(x)));
 check("one actual predecessor is selected in local obstruction",a.split("actual_predecessor k W d hk hcanon hW").length===2);
 check("all emitted prefix equalities use complete SAME join",[0,1,2].every(i=>a.includes("(hcols "+i+" (by omega)).trans h"+i)));
 check("both actual incoming carry modes are handled",a.includes("by_cases hng : carry (columnSum r L) L = 0"));
 check("three accepted zero-zero specializations only",a.split("ng_zero_zero").length-1===3);
 check("head specialization is output two",a.includes("ng_zero_zero _ 2 _ _"));
 check("second specialization is output sixteen",a.includes("ng_zero_zero _ 16 _ _"));
 check("third specialization is output eleven",a.includes("ng_zero_zero _ 11 _ _"));
 check("actual predecessor coefficients are one eight five",["0 = 1 at hp0","1 = 8 at hp1","2 = 5 at hp2"].every(x=>a.includes(x)));
 check("typed low and reflected depth-two equalities retained",a.includes("change carry (columnSum r L) 2 = 0 at hl2")&&a.includes("change carry (columnSum r L) (L-2) = 0 at hh2"));
 check("Global applies to the SAME actual predecessor",a.includes("(k-1) r L hcanonR hp0"));
 check("Global conjunct selection is exact",a.includes("(hglobal.2.2.2 hpositive).1"));
 check("Global arithmetic uses exact eight and five",a.includes("rw [hp1,hp2] at hbound"));
 check("growth exclusion uses accepted small-second bound",a.includes("growing_small_second_bound (columnSum r L) L 2"));
 check("growth exclusion uses actual emitted sixteen",a.includes("rw [ht1] at hsecond"));
 check("selector clock is exactly k at least three",I.api.raw_types[I.api.endpoints[1]].includes("(hk3 : 3 ≤ k)"));
 check("selector retains all original family hypotheses",["(hb : b ≤ 1)","(hc : c ≤ 1)","0 = 11","1 = 6+9*b","2 = 8+9*c"].every(x=>I.api.raw_types[I.api.endpoints[1]].includes(x)));
 check("selector only eliminates zero sum",b.includes("by_cases hzero : b+c = 0")&&I.api.raw_types[I.api.endpoints[1]].endsWith(": 1 ≤ b+c "));
 check("selector applies accepted Eleven public theorem once",b.split(E.module.split(".").at(-1)+"."+E.endpoint).length===2);
 check("accepted Eleven receives unchanged original actual caller",b.includes("k W b c d (by omega) hcanon hW hb hc h0 h1 h2"));
 check("FiveThirteen receives the SAME first predecessor",b.includes("(k-1) W 0 0 r (by omega) hcanonR (by omega)"));
 check("FiveThirteen public theorem applied once",b.split(F.module.split(".").at(-1)+"."+F.endpoint).length===2);
 check("all three actual first-predecessor prefix coordinates extracted",["List.cons.inj hprefixR","List.cons.inj hrtail","List.cons.inj hrtail2"].every(x=>b.includes(x)));
 check("both FiveThirteen branches preserved before exclusion",b.includes("rcases hbranches with hngBranch | hgBranch"));
 check("nongrowing actual second-predecessor prefix fully extracted",["List.cons.inj hprefixQ","List.cons.inj hqtail","List.cons.inj hqtail2"].every(x=>b.includes(x)));
 check("actual second-predecessor clock equality explicit",b.includes("have ht2 : k-1-1 = k-2 := by omega"));
 check("SAME canonical second predecessor transported",b.includes("have hcanonQ2 : Canonical (orbit 196 (k-2)) q L")&&b.includes("simpa only [ht2] using hcanonQ"));
 check("obstruction consumes SAME q and width L",b.includes("(k-2) L q (by omega) hcanonQ2 hL hq0 hq1 hq2"));
 check("growing FiveThirteen branch requires the contradictory zero selector",b.includes("⟨_hg,_hLW,_hb0,hc1,_hcases⟩"));
 check("selector does not reselect any row",!b.includes("actual_predecessor")&&!b.includes("canonical_exists"));
 check("source pair actual commit identity",I.publication.pair_metadata.sha===I.pair);
 check("source pair sole actual inactive parent",eq(I.publication.pair_metadata.parents.map(x=>x.sha),["7b306e7e3bb4f6fee122f43a09c56490e6e9e9d4"]));
 check("source pair exact two added paths",I.publication.delta.length===2&&I.publication.delta.every(x=>x.status==="added"));
 check("actual source complete readback",I.publication.source_readback.exact&&I.publication.source_readback.text===I.source);
 check("actual audit complete readback",I.publication.audit_readback.exact&&I.publication.audit_readback.text===I.audit);
 for(const [k,v] of Object.entries(I.activity))check("activity zero: "+k,v===0);
 check("new source remains unaccepted",I.status==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r126-eleven-six-eight-zero-branch-author-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed,source_only:true,native_execution:false,scalar_census:false};
})
