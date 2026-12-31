function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

const parseGlobalsForFinalAppend = function globals63(raw){
 const values={},unresolved=[],rows=[...raw.matchAll(/^([A-Za-z_]\w*)[ \t]*=[ \t]*([^\n]*)$/gm)];
 function normalize(s){let out="",quoted=false,escaped=false;for(let i=0;i<s.length;){const c=s[i];if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;out+=c;i++;continue;}const m=/^(True|False|None)\b/.exec(s.slice(i));if(m){out+={True:"true",False:"false",None:"null"}[m[1]];i+=m[0].length;}else{out+=c;i++;}}return out;}
 for(const r of rows){let s=r[2].trim();try{if(s.startsWith("json.loads(")&&s.endsWith(")"))values[r[1]]=JSON.parse(JSON.parse(s.slice(11,-1)));else{if(s.startsWith("(")&&s.endsWith(")"))s="["+s.slice(1,-1)+"]";values[r[1]]=JSON.parse(normalize(s));}}catch{unresolved.push(r[1]);}}
 return{values,unresolved};
};
function checkNative63FinalAppend(input, hashText, parseGlobals) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const json=name=>JSON.parse(input[name].raw);
  const pin=(name,expected)=>{const got=hashText(input[name].raw);check(name+".full_pin",same(got,expected||input[name].pin),{expected:expected||input[name].pin,actual:got});check(name+".remote_readback",input[name].readback===true);};
  const inv=json("inverse"),bundle=json("bundle"),chain=json("after_chain"),oldChain=json("before_chain");
  const obs=json("after_observation"),oldObs=json("before_observation"),manifest=json("after_manifest"),oldManifest=json("before_manifest");
  const globals=parseGlobals(input.controller.raw).values;
  const expectedPaths={
    ancestry:["checkpoint_parent","records","prefix_record_count","full_record_count","captured_main_ref.git_blob","captured_main_ref.sha256","prior_native63_author_ancestry","preserved_native63_author_prefix_count","native63_root_stage_capture"],
    manifest:["inspected_head"],
    observation:["manifest_sha256","evidence_ancestry_pin.git_blob","evidence_ancestry_pin.bytes","evidence_ancestry_pin.sha256","preparation.status","preparation.manifest.git_blob","preparation.manifest.sha256","preparation_status","native63_root_stage_capture"]
  };
  const names={ancestry:["before_chain","after_chain"],manifest:["before_manifest","after_manifest"],observation:["before_observation","after_observation"]};
  function place(q,path){const keys=path.split(".");let parent=q;for(const k of keys.slice(0,-1)){if(parent===null||typeof parent!=="object"||!Object.prototype.hasOwnProperty.call(parent,k))throw Error("Missing path "+path);parent=parent[k];}return {parent,key:keys[keys.length-1]};}
  check("inverse.schema",inv.schema==="P196_NATIVE63_ROOT_FINAL_DATA_INVERSE_V1");
  check("inverse.dataset_order",same(inv.datasets.map(x=>x.kind),["ancestry","manifest","observation"]));
  for(const name of ["inverse","bundle","ref","controller","root_freeze","before_chain","after_chain","before_manifest","after_manifest","before_observation","after_observation","suffix"])pin(name);
  for(const ds of inv.datasets){
    const [bn,an]=names[ds.kind];pin(bn,ds.before);pin(an,ds.after);
    check(ds.kind+".declared_path_set",same(ds.operations.map(o=>o.kind==="prepend_records"?"records":o.path),expectedPaths[ds.kind]));
    let q=json(bn);
    for(let i=0;i<ds.operations.length;i++){
      const op=ds.operations[i],tag=ds.kind+".forward."+i;
      if(op.kind==="prepend_records"){
        check(tag+".only_ancestry",ds.kind==="ancestry");
        check(tag+".old_length",q.records.length===op.old_length);
        check(tag+".new_length",op.old_length+op.prefix.length===op.new_length);
        q.records=op.prefix.concat(q.records);
      }else{
        check(tag+".field_kind",op.kind==="field");
        const {parent,key}=place(q,op.path),exists=Object.prototype.hasOwnProperty.call(parent,key);
        check(tag+".before_exists",exists===op.before_exists);
        if(exists)check(tag+".before_value",same(parent[key],op.before));
        parent[key]=op.after;
      }
    }
    check(ds.kind+".whole_forward_bytes",JSON.stringify(q,null,2)+"\n"===input[an].raw);
    q=json(an);
    for(let i=ds.operations.length-1;i>=0;i--){
      const op=ds.operations[i],tag=ds.kind+".reverse."+i;
      if(op.kind==="prepend_records"){
        check(tag+".prefix",same(q.records.slice(0,op.prefix.length),op.prefix));
        q.records=q.records.slice(op.prefix.length);
      }else{
        const {parent,key}=place(q,op.path);
        check(tag+".after_value",same(parent[key],op.after));
        if(op.before_exists)parent[key]=op.before;else delete parent[key];
      }
    }
    check(ds.kind+".whole_reverse_bytes",JSON.stringify(q,null,2)+"\n"===input[bn].raw);
  }
  const prefix=inv.datasets[0].operations.find(x=>x.kind==="prepend_records").prefix;
  check("append.exact_ten",prefix.length===10&&bundle.members.length===10);
  check("append.bundle_head",bundle.head===inv.head&&chain.checkpoint_parent===inv.head);
  check("append.author_head",bundle.author_head===oldChain.checkpoint_parent);
  check("append.exact_prefix",same(chain.records.slice(0,10),prefix));
  check("append.all_638_prior_rows_literal",same(chain.records.slice(10),oldChain.records)&&oldChain.records.length===638);
  check("append.new_counts",chain.records.length===648&&chain.prefix_record_count===648&&chain.suffix_record_count===119&&chain.full_record_count===767);
  check("append.count_relation",chain.full_record_count===chain.prefix_record_count+chain.suffix_record_count);
  check("append.suffix_pin_literal",same(chain.original47_ancestry,oldChain.original47_ancestry)&&same(chain.original47_ancestry,input.suffix.pin));
  const suffix=json("suffix");
  check("append.suffix_119",suffix.records.length===119);
  check("append.suffix_join_literal",chain.suffix_join_commit===oldChain.suffix_join_commit&&suffix.records[0].commit===chain.suffix_join_commit);
  check("append.prefix_end_join",chain.records[chain.records.length-1].parents.includes(chain.suffix_join_commit));
  const allCommits=chain.records.concat(suffix.records).map(x=>x.commit);
  check("append.no_duplicate_commit",new Set(allCommits).size===allCommits.length);
  for(let i=0;i<10;i++){
    const member=bundle.members[i],rec=prefix[i],name="metadata_"+i,meta=json(name);
    pin(name,member.pin);
    check(name+".bundle_bytes",input[name].raw===member.raw);
    check(name+".record_pin",same(member.pin,rec.metadata_pin));
    check(name+".commit",member.commit===rec.commit&&meta.sha===rec.commit);
    check(name+".tree",meta.tree.sha===rec.tree);
    check(name+".parents",same(meta.parents.map(p=>p.sha),rec.parents));
    check(name+".authenticated_url",meta.url===rec.authenticated_url&&meta.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+rec.commit);
    check(name+".single_parent",rec.parents.length===1);
    check(name+".continuous",rec.parents[0]===(i<9?prefix[i+1].commit:oldChain.checkpoint_parent));
  }
  pin("ref",bundle.ref);
  const ref=json("ref");
  check("ref.main",ref.ref==="refs/heads/main");
  check("ref.commit",ref.object.type==="commit"&&ref.object.sha===inv.head);
  check("ref.authenticated_url",ref.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/refs/heads/main");
  check("chain.current_ref",same(chain.captured_main_ref,bundle.ref));
  check("chain.capture_ref",same(chain.native63_root_stage_capture.current_ref,bundle.ref));
  check("chain.capture_head",chain.native63_root_stage_capture.head===inv.head);
  check("chain.capture_exact_ten",chain.native63_root_stage_capture.new_parent_records===10);
  check("chain.capture_no_live_equivalence",chain.native63_root_stage_capture.captured_only_not_live_equivalence===true);
  check("chain.capture_no_retries_or_invocations",chain.native63_root_stage_capture.metadata_retries===0&&chain.native63_root_stage_capture.history_requests===0&&chain.native63_root_stage_capture.source_invocations===0);
  check("chain.author_pin",same(chain.prior_native63_author_ancestry,input.before_chain.pin));
  check("chain.author_count",chain.preserved_native63_author_prefix_count===638);
  check("chain.raw_evidence_role",chain.native61_evidence_commit==="307c5cbef01d4efb87a55c9acfbe9dadad518b53");
  check("chain.canonical_adoption_role",chain.native61_canonical_adoption_commit==="0cb91b07205c8733d4381b64dae7c2926854925c");
  check("observation.raw_evidence_role",obs.native61_evidence_commit===chain.native61_evidence_commit);
  check("observation.canonical_adoption_role",obs.native61_canonical_adoption_commit===chain.native61_canonical_adoption_commit);
  check("controller.raw_role_exact",globals.NATIVE61_EVIDENCE_COMMIT===chain.native61_evidence_commit);
  check("controller.root_status",globals.NATIVE63_PLAN_STATUS==="ROOT_FROZEN_NATIVE63_TERMINAL_CONTINUATION");
  check("controller.inverse_pin",same(inv.controller,input.controller.pin)&&same(inv.root_freeze_inverse,input.root_freeze.pin));
  const ancestryStart=input.controller.raw.indexOf("def verify_current_main_evidence_ancestry63(");
  const ancestryEnd=input.controller.raw.indexOf("\ndef ",ancestryStart+1);
  const ancestryBody=input.controller.raw.slice(ancestryStart,ancestryEnd<0?input.controller.raw.length:ancestryEnd);
  check("controller.prefix_cap",ancestryBody.includes("1<=len(prefix)<=768"));
  check("controller.suffix_cap",ancestryBody.includes("1<=len(suffix)<=128"));
  check("controller.total_cap",ancestryBody.includes("require(len(records)<=896"));
  check("chain.within_caps",chain.prefix_record_count<=768&&chain.suffix_record_count<=128&&chain.full_record_count<=896);
  check("manifest.head",manifest.inspected_head===inv.head);
  check("manifest.71_subjects_unchanged",manifest.subjects.length===71&&same(manifest.subjects,oldManifest.subjects));
  check("manifest.providers_unchanged",same(manifest.providers,oldManifest.providers)&&manifest.provider_count===oldManifest.provider_count);
  check("manifest.limits_unchanged",same(manifest.limits,oldManifest.limits));
  check("observation.manifest_hash",obs.manifest_sha256===input.after_manifest.pin.sha256);
  check("observation.manifest_pin",same(obs.preparation.manifest,input.after_manifest.pin));
  check("observation.ancestry_pin",same(obs.evidence_ancestry_pin,input.after_chain.pin));
  check("observation.controller_pin",same(obs.controller,input.controller.pin)&&same(obs.preparation.controller,input.controller.pin));
  check("observation.no_remaining_freeze",obs.root_freeze_required===false);
  check("observation.truthful_stage_status",obs.preparation_status==="ROOT_FROZEN_FOR_EXACT_PHYSICAL_STAGE"&&obs.preparation.status===obs.preparation_status);
  check("observation.capture_literal",same(obs.native63_root_stage_capture,chain.native63_root_stage_capture));
  for(const key of ["accepted_registry","cumulative_consumption","selection_pin","continuation_pin","authenticated_history_snapshot","history_commit_confirmation","current_execution_authority","archive_input_transport","target_git_blobs"]){
    check("observation.unchanged."+key,same(obs[key],oldObs[key]));
  }
  check("review.no_invocation",inv.activation===false&&inv.source_invocations===0);
  return {schema:"P196_NATIVE63_FINAL_TEN_ROW_INDEPENDENT_CHECKS_V1",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass).length},checks,findings:checks.filter(x=>!x.pass)};
}
function auditNative63FinalAppend(input) { return checkNative63FinalAppend(input, textPin, parseGlobalsForFinalAppend); }
