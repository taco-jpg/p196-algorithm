function check428(map, inputMap) {
  const helper = JSON.parse(map.HELPERS);
  const H = Function(helper.H)();
  const E = Function(helper.E + ";return {apiDecl,publicExample,binderArgs,decl};")();
  const R = Function(helper.R + ";return {topBoundary,maskLeanPreservingLength};")();
  const X = Function(helper.X + ";return assertionBlocks;")();
  const api=JSON.parse(map.API), inv=JSON.parse(map.INVERSE), supply=JSON.parse(map.SUPPLY);
  const results=[];
  function check(name,pass,detail=""){results.push({name,pass:!!pass,detail});}
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function fields(s){let rest=s.trim(),out=[];for(;;){if(/^[∀∃]/u.test(rest)){out.push(rest);return out;}const m=R.maskLeanPreservingLength(rest);let p=0,b=0,c=0,pos=-1;for(let i=0;i<m.length;i++){const z=m[i];if(z==="(")p++;else if(z===")")p--;else if(z==="[")b++;else if(z==="]")b--;else if(z==="{")c++;else if(z==="}")c--;else if(z==="∧"&&p===0&&b===0&&c===0){pos=i;break;}}if(pos<0){out.push(rest);return out;}out.push(rest.slice(0,pos).trim());rest=rest.slice(pos+1).trim();}}
  function splitOr(s){let z=s.trim();if(z.startsWith("(")&&z.endsWith(")"))z=z.slice(1,-1).trim();const m=R.maskLeanPreservingLength(z);let d=0,p=0,a=[];for(let k=0;k<m.length;k++){if(m[k]==="(")d++;else if(m[k]===")")d--;else if(m[k]==="∨"&&d===0){a.push(z.slice(p,k).trim());p=k+1;}}a.push(z.slice(p).trim());return a;}
  for(const [key,ref] of Object.entries(inputMap.inputs)){
    check("identity:"+key,equal(H.ident(map[key]),ref.identity));
  }
  const pubDecl=api.declarations.filter(d=>!d.private),pubBlocks=X(map.PUBLIC),pubQueries=[...map.PUBLIC.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  check("public:count",pubDecl.length===10&&pubBlocks.length===10&&pubQueries.length===10);
  check("public:arguments",pubDecl.reduce((n,d)=>n+d.arity,0)===121);
  check("public:bodies",pubDecl.filter(d=>d.kind==="def").length===8);
  check("public:namespace",map.PUBLIC.includes("open Direct196Nongrowth.TwoEntryReversedClusterCertificate\n"));
  for(const d of api.declarations){
    const actual=E.apiDecl(map.SOURCE,d.name);
    check("own:header:"+d.name,actual.header===d.header);
    check("own:body:"+d.name,actual.body===d.body);
    check("own:declaration:"+d.name,equal(H.ident(actual.declaration),d.identity));
    check("own:arguments:"+d.name,equal(actual.args,d.args)&&actual.arity===d.arity);
  }
  pubDecl.forEach((d,i)=>{
    check("public:complete-application:"+d.name,pubBlocks[i]===E.publicExample(d));
    check("public:axiom-query:"+d.name,pubQueries[i]===d.qualified);
  });
  const chunks=[map.PARENT_FULL,map.H11_PUBLIC,map.H6_PUBLIC,map.NEW_H4_PUBLIC,map.PUBLIC];
  const imports=[...new Set(chunks.flatMap(b=>[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1])))];
  const combined=imports.map(x=>"import "+x).join("\n")+"\n\n"+chunks.map(b=>b.replace(/^import .+\n/gm,"").replace(/^\n+/,"")).join("\n");
  check("full:exact-assembly",combined===map.FULL);
  const blocks=X(map.FULL),queries=[...map.FULL.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  check("full:inventory",blocks.length===386&&queries.length===386&&new Set(queries).size===386);
  let args=0,bodies=0;
  for(let i=0;i<blocks.length;i++){
    const expected=api.assertions[i],b=blocks[i];let t=b.slice(7).trim();
    const c=R.topBoundary(t,"colon"),binders=t.slice(0,c).trim();t=t.slice(c+1).trim();
    const a=R.topBoundary(t,"assign"),type=t.slice(0,a).trim(),proof=t.slice(a+2).trim(),ordered=E.binderArgs(binders);
    args+=ordered.length;if(/\brfl\b/.test(proof)||(/SameIncomingDigits/.test(type)&&/constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(proof)))bodies++;
    check("audit:query:"+i,queries[i]===expected.query);
    check("audit:binders:"+i,binders===expected.binders&&equal(ordered,expected.args));
    check("audit:type:"+i,type===expected.type);
    check("audit:proof:"+i,proof===expected.proof);
    check("audit:whole:"+i,b===expected.block&&equal(H.ident(b),expected.identity));
  }
  check("full:arguments-and-bodies",args===3675&&bodies===219);
  let offset=0;chunks.forEach((chunk,n)=>{const bs=X(chunk);bs.forEach((b,k)=>check("literal-chunk:"+n+":"+k,blocks[offset+k]===b));offset+=bs.length;});
  for(const d of api.owner_contracts){
    const owner=map["OWNER_"+d.source_role],actual=E.apiDecl(owner,d.name);
    check("owner:identity:"+d.qualified,equal(H.ident(owner),d.owner));
    check("owner:full-declaration:"+d.qualified,actual.declaration===d.declaration&&equal(H.ident(actual.declaration),d.identity));
    check("owner:query:"+d.qualified,queries.includes(d.qualified));
  }
  for(const d of [...api.primitive_used,...api.base_contracts]){
    const owner=d.source_identity.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"?map.FOUNDATION:map.GROWING;
    check("base-owner:"+d.name,equal(H.ident(owner),d.source_identity));
    check("base-declaration:"+d.name,owner.includes(d.declaration));
    check("base-query:"+d.name,queries.includes(d.qualified));
  }
  const flat=E.apiDecl(map.DIRECT_TRANSPORT,"FlatNineAt");
  check("flat-owner",flat.declaration===api.flat_owner.declaration&&equal(H.ident(map.DIRECT_TRANSPORT),api.flat_owner.owner));
  check("flat-query",queries.includes(flat.qualified));
  const decl=n=>api.declarations.find(d=>d.name===n);
  for(const d of pubDecl.filter(d=>d.kind==="def")){
    check("scope-fields:"+d.name,equal(fields(d.body),supply.new_predicate_fields[d.name]));
    check("body-audit:"+d.name,X(map.PUBLIC).some(b=>b===E.publicExample(d)));
  }
  check("trace:forall-whole",fields(decl("ClusterTrace").body).length===2&&fields(decl("ClusterTrace").body)[1].startsWith("∀ n, n < count →"));
  check("resolution:whole-old-first",fields(decl("ClusterResolutionData").body).length===13&&fields(decl("ClusterResolutionData").body)[0]==="ClusterStateAt W P q h p g u v i");
  check("resolution:scoped-witnesses",fields(decl("ClusterResolutionData").body).at(-1).startsWith("∃ count path,"));
  check("endpoint:scoped-count",fields(decl("UniformEndpointAt").body).length===1);
  check("states:nine",splitOr(decl("ClusterStateAt").body).length===9);
  check("low:nine-classified-families",splitOr(decl("ClusterLowAt").body).length===9);
  const ef=fields(decl("ClusterEdgeAt").body);
  check("edges:strict-progress",ef[0]==="i < t"&&ef[1]==="t ≤ j");
  check("edges:ten-record-families",splitOr(ef[2]).length===10);
  const common=E.apiDecl(map.OWNER_RH,"reversed_h_to_existing_exit").binders.replace("(state : ReversedHNineAt W P q h p g u v i)","(state : ClusterStateAt W P q h p g u v i)");
  check("macro:literal22",decl("cluster_macro_step").binders===common);
  check("endpoint:literal22",decl("cluster_to_classified_terminal").binders===common);
  for(const edge of supply.macro_families){
    check("graph:source:"+edge.index,map.GRAPH.includes(edge.source.git_blob)&&equal(H.ident(map["OWNER_"+edge.source_role]),edge.source));
    const re=new RegExp("\\b"+edge.theorem+" W P q h p g u v i j","g");
    check("macro:one-public-call:"+edge.index,[...map.SOURCE.matchAll(re)].length===1);
    check("macro:full-record:"+edge.index,ef[2].includes(edge.full_record.split(" ∧")[0])||["H6","HIGH"].includes(edge.source_role));
  }
  check("h11:reuse-returned-count",map.SOURCE.includes("(ReversedHDepartureAt W P q h p g u v) (i + 2) j transported.2.2"));
  check("h4:reuse-returned-count",map.SOURCE.includes("(ReversedPDepartureAt W P q h p g u v) (i + 2) j transported.2.2"));
  check("fuel:no-acyclicity",map.SOURCE.includes("j - start ≤ fuel")&&map.SOURCE.includes("ih t (by omega) (by omega) nextState beforeNext"));
  check("path:complete-edges",decl("ClusterTrace").body.includes("ClusterEdgeAt W P q h p g u v (path n) (path (n + 1)) j"));
  check("path:prepend-same",map.SOURCE.includes("| n + 1 => path n")&&map.SOURCE.includes("exact walk.2 n (by omega)"));
  check("terminal:classified-low",decl("ClusterTerminalAt").body.includes("ClusterLowAt W P q h p g u v t"));
  check("terminal:full-direct-flat",decl("ClusterDirectFlatAt").body==="H4NineAt W P q h p g u v t 8 9 9 0 1 0 1 ∧\n  FlatNineAt P h p g t");
  check("source:no-scalar-helper",!map.SOURCE.includes("private theorem")||api.declarations.filter(d=>d.private).map(d=>d.name).join(",")==="select_uniform_endpoint");
  const clean=R.maskLeanPreservingLength(map.SOURCE);
  check("source:no-unavailable-or-admitted-proof",!(/\b(sorry|admit|axiom|by_contra|native_decide|Nat\.find)\b/.test(clean)));
  check("source:four-imports",[...map.SOURCE.matchAll(/^import /gm)].length===4);
  check("source:strict-options",map.SOURCE.includes("set_option autoImplicit false\nset_option Elab.async false"));
  check("inverse:source-addition",inv.source_addition.before===null&&inv.source_addition.body===map.SOURCE&&equal(H.ident(map.SOURCE),inv.source_addition.after));
  check("inverse:public-addition",inv.public_audit_addition.before===null&&inv.public_audit_addition.body===map.PUBLIC);
  const [prefix,append]=inv.full_audit.changes;
  check("inverse:forward",map.PARENT_FULL.startsWith(prefix.before)&&prefix.after+map.PARENT_FULL.slice(prefix.before.length)+append.text===map.FULL);
  check("inverse:backward",map.FULL.startsWith(prefix.after)&&map.FULL.endsWith(append.text)&&prefix.before+map.FULL.slice(prefix.after.length,map.FULL.length-append.text.length)===map.PARENT_FULL);
  const peer=JSON.parse(map.NEW_H4_PEER);
  for(const member of peer.members)check("peer:new-H4:"+member.path,equal(H.ident(member.body),member.identity));
  check("peer:new-H4-source",JSON.stringify(peer.selected).includes(H.ident(map.OWNER_NEW_H4).git_blob));
  check("peer:H11-source",map.H11_PEER.includes(H.ident(map.OWNER_H11).git_blob));
  const failed=results.filter(x=>!x.pass);
  return {schema:"P196.R428.SourceCheckReport.v1",status:failed.length?"FAIL_SOURCE_DATA_CHECKS":"PASS_SOURCE_DATA_CHECKS_UNCOMPILED",checks:results.length,passed:results.length-failed.length,failed:failed.length,failures:failed,results,inventory:{public:[10,121,8],full:[386,args,bodies]},execution:{native:0,host:0,provider:0,ref:0,enumeration:0},qualification:"Text/API/identity comparisons only; no Lean parser, elaborator, kernel, or axiom-query execution."};
}
