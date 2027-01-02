function buildFullCollisionSix(base,scope,specs,identityOf){
 let current=base;const spans=[];
 const replace=(label,before,after)=>{if(before===after||current.split(before).length!==2)throw Error("nonunique or unchanged "+label);const at=current.indexOf(before);spans.push({span:spans.length+1,label,start_utf16:at,before,after,before_identity:identityOf(before),after_identity:identityOf(after)});current=current.slice(0,at)+after+current.slice(at+before.length);};
 const fn=(s,n)=>{const p=s.indexOf("def "+n+"(");if(p<0)throw Error(n);const z=s.slice(p).search(/\n(?:def |class )/);return s.slice(p,z<0?s.length:p+z+1);};
 const oldStem="original196-weighted-prefix-projection-four-source-current15-artifact-only";
 const start=base.indexOf('"""'),end=base.indexOf('"""',start+3)+3;
 replace("six-source scope documentation",base.slice(start,end),'"""Six fresh original196 prefix/projection and full counted collision sources over fifteen exact copies.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone stages, freezes, activates and creates original bindings.\nTarget4 requires targets3 and2; target6 requires targets1,4 and5 FULL PASS in this same original run.\nThe fifteen original copied-object qualifications and all verification/resource/denial guards remain literal.\nNo accepted proof is compiled or replayed; no literal196 disproof is claimed.\n"""');
 replace("new static prefix",'PREFIX = "research/checkpoints/'+oldStem+'"','PREFIX = "'+scope.prefix+'"');
 replace("new artifact directory",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldStem+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+scope.stem+'-" + RUN)');
 replace("new owned marker",'CLAIM_MARKER = "ORIGINAL196_WEIGHTED_PREFIX_PROJECTION_FOUR_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED"','CLAIM_MARKER = "'+scope.claim_marker+'"');
 replace("six exact original source identities",base.match(/^TARGET_SOURCES = .+$/m)[0],"TARGET_SOURCES = ("+specs.map(x=>JSON.stringify(x.source.git_blob)).join(", ")+")");
 replace("six exact source import audit contracts",base.match(/^TARGET_SPECS = json\.loads\(r'''[\s\S]*?'''\)/m)[0],"TARGET_SPECS = json.loads(r'''"+JSON.stringify(specs,null,2)+"''')");
 let p=fn(base,"preflight");
 const updates=[
 ['"FOUR_FRESH_PREFIX_PROJECTION_SOURCES_TWO_SELECTED_EDGES_NO_ACCEPTED_REPLAY"','"SIX_FRESH_FULL_COLLISION_SOURCES_FIVE_SELECTED_EDGES_NO_ACCEPTED_REPLAY"'],
 ['"Exact original196 four-source prefix/projection catalog"','"Exact original196 six-source full collision catalog"'],
 ['if len(TARGETS) != 4 or len(TARGET_SPECS) != 4:','if len(TARGETS) != 6 or len(TARGET_SPECS) != 6:'],
 ['"Exactly the four reviewed prefix/projection sources are selected"','"Exactly the six reviewed prefix/projection and collision sources are selected"'],
 [p.match(/    expected_edges = json\.loads\(r'''[^\n]+'''\)/)[0],"    expected_edges = json.loads(r'''"+JSON.stringify(scope.selected_edges)+"''')"],
 ['CATALOG["audit_vector"] != [5, 1, 4, 7]','CATALOG["audit_vector"] != [5, 1, 4, 7, 4, 4]'],
 ['"Exact selected dependency policy or seventeen ordered audits differ"','"Exact selected dependency policy or twenty-five ordered audits differ"'],
 ['"targets": 4, "inline_audits": 17, "imported_audits": 17','"targets": 6, "inline_audits": 25, "imported_audits": 25']
 ];
 for(const[a,b]of updates){if(p.split(a).length!==2)throw Error("preflight subspan "+a);p=p.replace(a,b);}
 replace("preflight six sources and exact five edges",fn(base,"preflight"),p);
 const u=fn(base,"upload_package");replace("new artifact prefix",u,u.replace(oldStem,scope.stem));
 const a=fn(base,"root_file_creation_authority");replace("six typed fresh creation records",a,a.replace("if len(ids) > 4","if len(ids) > 6"));
 const m=fn(base,"main");replace("six-target stage label",m,m.replace("ORIGINAL_FOUR_FRESH_PREFIX_PROJECTION_SOURCE_CHECKS","ORIGINAL_SIX_FRESH_PREFIX_PROJECTION_COLLISION_SOURCE_CHECKS"));
 let f=base;for(const s of spans){if(f.split(s.before).length!==2)throw Error("forward span");f=f.replace(s.before,s.after);}
 let inv=current;for(const s of spans.slice().reverse()){if(inv.split(s.after).length!==2)throw Error("inverse span");inv=inv.replace(s.after,s.before);}
 if(f!==current||inv!==base)throw Error("inverse mismatch");
 return{controller:current,delta:{schema:"ORIGINAL196_FOUR_TO_SIX_CURRENT15_EXACT_SCOPE_DELTA_V1",base:identityOf(base),selected:identityOf(current),spans,forward_exact:true,inverse_exact:true,all_fifteen_provider_qualification_hydration_bytes_unchanged:true,limits_native_runtime_routes_and_once_only_semantics_unchanged:true,selected_edges:scope.selected_edges,audit_vector:[5,1,4,7,4,4]}};
}