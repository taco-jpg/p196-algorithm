function sha256Bytes(input) {
  const bytes=Array.from(input);
  if(bytes.some(n=>!Number.isInteger(n)||n<0||n>255))throw Error('Invalid byte');
  const length=bytes.length;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  bytes.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  for(let off=0;off<bytes.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const x=w[i-15],y=w[i-2],s0=ro(x,7)^ro(x,18)^(x>>>3),s1=ro(y,17)^ro(y,19)^(y>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return {sha256:h.map(n=>n.toString(16).padStart(8,"0")).join(""),bytes:length};
}
function utf8Bytes(text){const out=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function sha256Text(text){return sha256Bytes(utf8Bytes(text));}


function deriveNativeWitnessOfficial(V) {
  const positions=(s,x)=>{const a=[];for(let i=s.indexOf(x);i>=0;i=s.indexOf(x,i+x.length))a.push(i);return a;};
  function machine(parent,label){
    let value=parent;const operations=[];
    return {
      replace(from,to,count) {
        const ps=positions(value,from);
        if(ps.length!==count)throw Error(label+" literal count "+count+" != "+ps.length+" for "+from.slice(0,90));
        const before=value,outs=ps.map((p,i)=>p+i*(to.length-from.length));let next="",last=0;
        for(const p of ps){next+=value.slice(last,p)+to;last=p+from.length;}next+=value.slice(last);
        operations.push({from,to,count,positions_in_input:ps,positions_in_output:outs,input_sha256:sha256Text(before).sha256,output_sha256:sha256Text(next).sha256});
        value=next;
      },
      finish(){
        let inverse=value;
        for(const o of [...operations].reverse()){
          if(sha256Text(inverse).sha256!==o.output_sha256)throw Error("Inverse intermediate output");
          for(const p of [...o.positions_in_output].reverse()){
            if(inverse.slice(p,p+o.to.length)!==o.to)throw Error("Inverse exact position");
            inverse=inverse.slice(0,p)+o.from+inverse.slice(p+o.to.length);
          }
          if(sha256Text(inverse).sha256!==o.input_sha256)throw Error("Inverse intermediate input");
        }
        if(inverse!==parent)throw Error("Inverse parent mismatch");
        return {source:value,derivation:{schema:"p196-native-witness-official-literal-derivation-v1",label,parent_sha256:sha256Text(parent).sha256,parent_bytes:sha256Text(parent).bytes,target_sha256:sha256Text(value).sha256,target_bytes:sha256Text(value).bytes,operations,operation_count:operations.length,replacement_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,subject_calls:0}};
      }
    };
  }
  const adapter=V.guard.slice(V.guard.indexOf("def accepted_primary_view("),V.guard.indexOf("\ndef require_dependencies(")).trimEnd();
  const oldAdapter=V.parentScope.slice(0,V.parentScope.indexOf("\ndef source_scope(")).trimEnd();
  const m=machine(V.parentScope,"scope");
  m.replace(oldAdapter,adapter,1);
  m.replace("b5b81a5d9538875562d7a152e5590f9effa2194f","cdb9b41db94c37056b0d561753e381f8407c8b59",1);
  m.replace("reproduction/actual196_profile_compact_clause_characterization_41ada/hosted_first_compile",V.cfg.prefix,1);
  m.replace("7561be8698f1c81797b5b0899a221763be38c943285a61eb10ba27c89432d8f8",V.endpointSHA,1);
  m.replace("ProfileCompactClauseCharacterization",V.cfg.group,4);
  m.replace("Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization",V.cfg.namespace,1);
  m.replace("dadc8bd33d855d092cffb5c95782ad561b395245c3de299d76d202185b04b604",V.cfg.source_sha256,1);
  const oldInventory="    need(inventory['prospective_total_module_closure'] == 87 and inventory['accepted_dependency_modules'] == 86 and\n         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,\n         'Source inventory scope')";
  const newInventory="    need(inventory['schema'] == 'p196-profile-compact-native-witness-accepted-import-inventory-v1' and\n         inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and\n         inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and\n         inventory['prospective_total_module_closure'] == 91 and inventory['accepted_dependency_modules'] == 90 and\n         inventory['direct_imports'] == inventory['direct_p196_imports'] ==\n         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',\n          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and\n         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,\n         'Source inventory scope')";
  m.replace(oldInventory,newInventory,1);
  const oldUnion=V.parentScope.slice(V.parentScope.indexOf("    contracts_path = G /"),V.parentScope.indexOf("    protected_files = []"));
  m.replace(oldUnion,V.unionTemplate.replace("__CONTRACTS_SHA__",V.contractSHA),1);
  m.replace("    protected_files = []",V.inputGuardTemplate.replace("__INPUTS_SHA__",V.inputsSHA)+"    protected_files = []",1);
  m.replace("len(protected_files) == 172","len(protected_files) == 180",1);
  const scope=m.finish();
  const w=machine(V.parentWrapper,"wrapper");
  w.replace(V.parentScope,scope.source,1);
  w.replace("'profile_compact_clause_characterization/first_compile'","'profile_compact_native_witness/first_compile'",1);
  w.replace("SOURCE_PLAN_SHA = '7561be8698f1c81797b5b0899a221763be38c943285a61eb10ba27c89432d8f8'","SOURCE_PLAN_SHA = '"+V.endpointSHA+"'",1);
  w.replace("INVENTORY_SHA = '2a932ba86b7506d366e2ae930aaaa032c3d9196e68fa3d9ca276d04b06c67a94'","INVENTORY_SHA = '"+V.inventorySHA+"'",1);
  w.replace("COMPILE_HARNESS_SHA = 'e4e420b1832f97a1e8b74947beaba89e7c06ad9cf101628c2c6152dd695d3681'","COMPILE_HARNESS_SHA = '"+V.harnessSHA+"'",1);
  w.replace("ProfileCompactClauseCharacterization",V.cfg.group,2);
  w.replace("AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization","AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness",1);
  w.replace("PASS_PROFILE_COMPACT_CLAUSE_CHARACTERIZATION_FIRST_REPLAY_SOURCE_REVIEW","PASS_PROFILE_COMPACT_NATIVE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW",1);
  w.replace("p196-profile-compact-clause-characterization-first-replay-invocation-v1","p196-profile-compact-native-witness-first-replay-invocation-v1",1);
  const wrapper=w.finish();
  const defs=["need","sha","write","_audit","protected"];
  const block=(s,n)=>{const i=s.indexOf("def "+n+"("),e=s.indexOf("\ndef ",i+1);if(i<0)throw Error("Function missing "+n);return s.slice(i,e<0?s.length:e+1);};
  const unchanged=defs.map(name=>{const a=block(V.parentWrapper,name),b=block(wrapper.source,name);if(a!==b)throw Error("Unchanged helper "+name);return{name,...sha256Text(a),exact:true};});
  if(!wrapper.source.includes("PLAN_SHA = '__ACTUAL_PLAN_SHA__'"))throw Error("Missing unbound plan sentinel");
  return {scope:scope.source,wrapper:wrapper.source,scope_derivation:scope.derivation,wrapper_derivation:wrapper.derivation,unchanged_helpers:unchanged,adapter,adapter_sha256:sha256Text(adapter).sha256};
}
