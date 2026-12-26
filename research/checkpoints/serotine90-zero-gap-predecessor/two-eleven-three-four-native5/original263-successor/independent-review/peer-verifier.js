function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}



function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


function scanPythonSource(source) {
  const errors=[], stack=[];
  let mode="code", quote="", triple=false, escaped=false, line=1, start=0, comment=false;
  for(let i=0;i<source.length;i++){
    const ch=source[i],tri=source.slice(i,i+3);
    if(comment){if(ch==="\n"){comment=false;line++;}continue;}
    if(mode==="string"){
      if(ch==="\n"){
        if(!triple&&!escaped){errors.push({line:start,error:"newline in unterminated short string"});mode="code";quote="";}
        line++;escaped=false;continue;
      }
      if(escaped){escaped=false;continue;}
      if(ch==="\\"){escaped=true;continue;}
      if(triple&&tri===quote.repeat(3)){mode="code";i+=2;quote="";triple=false;continue;}
      if(!triple&&ch===quote){mode="code";quote="";continue;}
      continue;
    }
    if(ch==="\n"){line++;continue;}
    if(ch==="#"){comment=true;continue;}
    if(ch==="'"||ch==='"'){mode="string";quote=ch;triple=tri===ch.repeat(3);start=line;if(triple)i+=2;continue;}
    if("([{".includes(ch))stack.push({ch,line});
    else if(")]}".includes(ch)){const prior=stack.pop();if(!prior||"([{".indexOf(prior.ch)!==")]}".indexOf(ch))errors.push({line,error:"unmatched closing delimiter",ch});}
  }
  if(mode==="string")errors.push({line:start,error:"unterminated final string"});
  if(stack.length)errors.push({error:"unclosed delimiters",stack});
  return errors;
}

function reviewOriginal263CarrierComponent(input) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const rec=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 const constants=s=>JSON.parse(s.match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 const functions=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>{const end=s.indexOf('\n\nif __name__',m.index);return[m[1],s.slice(m.index,ms[i+1]?.index??(end<0?s.length:end)).trimEnd()];}));};
 const n=input.selected,o=input.historical;
 const pins={authority:"388f4fc17b15e0dd8d6a5cbf604e4f13a386039d",spec:"3db1b55d168cccda8af2e490fa0eec60d6a7efa3",constants:"ad24237a232410fb930bd6ab94f0c413e9032e15",inputs:"a65e9a450287491aec36f49ed0a95618532d4011",provider:"29bbbd749130c233caa19047936641d812fc650b",collector:"5ef6c26ebeb6cd3662e5f319dbd26289465e537f"};
 for(const[k,p]of Object.entries(pins)){const r=n[k],got=rec(r.body);ck("selected identity "+k,r.git_blob===p&&got.computed_git_blob===p&&got.bytes===r.bytes&&(!r.sha256||got.sha256===r.sha256));}
 for(const[k,p]of Object.entries({authority:"a319f805baa45694e76dbca7377aa03122dcf609",spec:"7d6ef9aeac1ce61e18869c9aaa4cb8f732f416bc",constants:"1ebf209fd8bd53ce74dd4396bab22bcec4c865ac",inputs:"a08ddfcafcadee06e8a3a253b6586a4b5c55c124",null_manifest:"2b0e90add7536723b5ed2d36b7093d3120f72483"}))ck("historical identity "+k,o[k].git_blob===p&&gitBlob(o[k].body)===p);
 for(const[k,p]of Object.entries({original263_log:"5f3858b969914d20740fafa12bc16c7a37896b30",repair_receipt:"2676a68b7612f2d809663696c537ec0948c56238",repair_peer:"274a68bedcd2f6105b0ab9d0f149552bda55cd3b"}))ck("original evidence "+k,input[k].git_blob===p&&gitBlob(input[k].body)===p);
 const s=JSON.parse(n.spec.body),p=s.parent,h=JSON.parse(o.spec.body),t=constants(n.constants.body),ot=constants(o.constants.body),provider=JSON.parse(n.provider.body),collector=JSON.parse(n.collector.body),f=functions(n.authority.body),of=functions(o.authority.body);
 ck("20 historical reader functions and27 current",Object.keys(of).length===20&&Object.keys(f).length===27);
 for(const k of Object.keys(of))ck("literal inherited reader "+k,of[k]===f[k]);
 const added=["require_current_carrier","current_carrier_paths","current_archive_identity","validate_current_binding","inspect_current_carrier","prepare_current_raw_views","authenticate_current_inputs"];
 ck("exact seven appended carrier functions",eq(Object.keys(f).filter(x=>!(x in of)),added));
 ck("historical257 parent and whole spec remain unchanged",eq(s.retained257.parent,h.parent)&&s.retained257.historical_authority_spec_git_blob===o.spec.git_blob);
 ck("actual failed263 source run job attempt",p.source_commit==="8dfdeaf96b54bbb6af66b111e756378774b11cba"&&p.run_id===51968590676&&p.job_id===160678017165&&p.run_attempt===1&&p.terminal_conclusion==="failure");
 ck("provider joins exact failed run/job",provider.run.id===p.run_id&&provider.run.head_sha===p.source_commit&&provider.run.conclusion==="failure"&&provider.run.run_attempt===1&&provider.job.id===p.job_id&&provider.job.run_id===p.run_id&&provider.job.head_sha===p.source_commit&&provider.job.conclusion==="failure");
 const art=provider.artifacts.artifacts[0];
 ck("one exact outer263 artifact",provider.artifacts.artifacts.length===1&&art.id===p.artifact.id&&art.id===17920396111&&art.size_in_bytes===2044551331&&art.size_in_bytes===p.artifact.bytes&&art.digest==="sha256:"+p.artifact.sha256&&art.name===p.artifact.name);
 ck("263 endpoint and known whole SHA",p.artifact.archive_download_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17920396111/zip"&&p.artifact.sha256==="49a6371fe4b864dcec8b6e6526792b93f234397464492d63a940f7f971d9007d");


 ck("exact original263 raw binding joins saved collector",eq(p.binding,collector.binding)&&p.binding.bytes===76583&&p.binding.computed_git_blob==="b182af84ef0b458f5cf9ff86a652de08e42f0e79");
 ck("actual239 payload plus binding and40 missing",p.expected_payloads===239&&p.expected_total_files===240&&collector.copied_files===239&&eq(p.expected_missing,collector.missing)&&p.expected_missing.length===40&&new Set(p.expected_missing).size===40);
 ck("actual old257 retained and historical intake measured1",collector.original257_complete_zip_retained===true&&collector.current_parent_acquisitions===1&&collector.current_parent_acquisition_count_known===true&&collector.acceptance_claimed===false&&eq(collector.custody_errors,[])&&eq(collector.unverified_diagnostic_files,{}));
 const steps=provider.job.steps;
 ck("actual intake and restore pass followed by build failure",steps.find(x=>x.number===7)?.conclusion==="success"&&steps.find(x=>x.number===8)?.conclusion==="success"&&steps.find(x=>x.number===9)?.conclusion==="failure"&&steps.find(x=>x.number===10)?.conclusion==="skipped"&&steps.find(x=>x.number===11)?.conclusion==="skipped");
 const rawObjects=[];
 for(const line of input.original263_log.body.split(/\r?\n/)){const m=line.match(/^\S+\s+(\{.*\})$/);if(m)try{rawObjects.push(JSON.parse(m[1]));}catch{}}
 ck("actual one-line let-alias failure appears in whole log",input.original263_log.body.includes("tactic 'assumption' failed")&&input.original263_log.body.includes("[0, 1, carry v 2, b, c] = [0, 1, a, b, c]"));
 ck("collector summary appears literally in saved original log",rawObjects.some(x=>eq(x,collector)));
 for(const[k,v]of Object.entries(s.historical_observations))ck("raw log observation "+k,rawObjects.some(x=>eq(x,v.raw_json)));
 const fail=s.historical_failed_fresh_scope,partial="lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean";
 ck("zero failed fresh sets admitted",fail.complete_fresh_sets===0&&eq(fail.reusable_fresh_products,[])&&eq(fail.rejected_partial_products,[partial]));
 ck("35 fresh paths remain exact",eq(fail.fresh_product_paths,t.APPLICATION_FRESH_PRODUCT_PATHS)&&eq(t.APPLICATION_FRESH_PRODUCT_PATHS,ot.APPLICATION_FRESH_PRODUCT_PATHS)&&fail.fresh_product_paths.length===35);
 ck("34 products plus6 receipts are the exact40 missing",eq(fail.missing_fresh_products,[...fail.fresh_product_paths].filter(x=>x!==partial).sort())&&fail.missing_later_receipts.length===6&&eq([...fail.missing_fresh_products,...fail.missing_later_receipts].sort(),p.expected_missing));
 const inv=(missing,products)=>eq(missing,p.expected_missing)&&eq([...products].sort(),[partial])&&new Set(missing).size===40;
 ck("positive saved partition",inv(p.expected_missing,[partial]));
 ck("omitted missing path rejected",!inv(p.expected_missing.slice(1),[partial]));
 ck("duplicate replacement missing path rejected",!inv([...p.expected_missing.slice(0,-1),p.expected_missing[0]],[partial]));
 ck("extra fresh product rejected",!inv(p.expected_missing,[partial,fail.missing_fresh_products[0]]));
 ck("retained257 exact three-field identity and path",s.retained257.member==="original/original257.zip"&&eq(s.retained257.exact_record,{bytes:1910172905,computed_git_blob:"53864ac71dba9cba4a3c2ee6ce50a71583f76b23",sha256:"380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21"}));
 ck("28 retained 63 final fiveFIRST/full59 and limits unchanged",eq(s.scope,h.scope)&&eq(s.limits,h.limits)&&s.scope.retained_products===28&&s.scope.final_products===63&&s.scope.first_replays===5&&s.scope.full_endpoints===5&&s.scope.explicit_arguments===59);
 ck("genuine10474-byte cc449 baseline retained",eq(s.custody.current_baseline_ledger,t.ORIGINAL257_LEDGER)&&eq(t.ORIGINAL257_LEDGER,ot.ORIGINAL257_LEDGER)&&t.ORIGINAL257_LEDGER.bytes===10474&&t.ORIGINAL257_LEDGER.computed_git_blob==="cc449b5bd54d248bc7df4c6f8381be1e27768321");
 ck("future evidence leaves NULL",s.current_native5.ready===false&&Object.entries(s.current_native5).filter(([k])=>k!=="ready").every(([,v])=>v===null));
 const m=t.APPLICATION_MODULES[0],oldPin="15e214da28e9a557f919cde2f104b6cb99f9d033",newPin="679145c7099c9b240474804fc64104377522ada9";
 const norm=JSON.parse(JSON.stringify(t));
 norm.APPLICATION_BLOBS[m]=oldPin;norm.APPLICATION_SOURCE_INPUTS[0].git_blob=oldPin;norm.APPLICATION_SOURCE_INPUTS[0].bytes=7184;
 const row=norm.APPLICATION_SOURCE_GRAPH.find(x=>x.module===m);row.git_blob=oldPin;row.bytes=7184;
 norm.SOURCE_ASSEMBLY_INDEXES.pop();norm.SOURCE_PEER_INDEXES.pop();
 ck("constants only exact three pins/two lengths/two provenance entries",eq(norm,ot)&&t.APPLICATION_BLOBS[m]===newPin&&t.APPLICATION_SOURCE_INPUTS[0].git_blob===newPin&&t.APPLICATION_SOURCE_INPUTS[0].bytes===7186&&t.SOURCE_ASSEMBLY_INDEXES.at(-1)===input.repair_receipt.git_blob&&t.SOURCE_PEER_INDEXES.at(-1)===input.repair_peer.git_blob);
 ck("five complete public/result/audit maps unchanged",["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_ENDPOINTS"].every(k=>eq(t[k],ot[k])));
 ck("inputs only exact constants pin and6-peer count",n.inputs.body.replace("ad24237a232410fb930bd6ab94f0c413e9032e15","1ebf209fd8bd53ce74dd4396bab22bcec4c865ac").replace("len(t.SOURCE_PEER_INDEXES) == 6","len(t.SOURCE_PEER_INDEXES) == 5")===o.inputs.body);
 ck("historical manifest remains exact old59-field template",eq(s.historical_null_manifest,JSON.parse(o.null_manifest.body)));
 ck("all49 historical fixed records have full supplied bytes",Object.keys(s.historical_fixed_file_records).length===49&&eq(Object.keys(s.historical_fixed_file_records).sort(),Object.keys(o.fixed_file_bodies).sort()));
 for(const[path,pin]of Object.entries(s.historical_fixed_file_records)){const got=rec(o.fixed_file_bodies[path]);ck("historical fixed identity "+path,Object.entries(pin).every(([k,v])=>got[k]===v));}
 ck("historical15e kept separate from current679",s.historical_fixed_file_records[t.APPLICATION_SOURCE_INPUTS[0].canonical_path].computed_git_blob===oldPin&&s.selected_repair.historical_source===oldPin&&s.selected_repair.current_source===newPin);


 const must=(name,label,parts)=>ck(label,parts.every(x=>f[name].includes(x)));
 ck("owned outer paths distinct from historical paths",Object.values(s.runtime).length===4&&new Set(Object.values(s.runtime)).size===4&&Object.values(s.runtime).every(x=>!x.includes("/")&&x.includes("original263")&&!Object.values(h.runtime).includes(x)));
 must("require_current_carrier","strict current263 identity and reviewed source",['p["terminal_conclusion"] == "failure"','art["id"] == 17920396111','p["expected_payloads"] == 239','p["expected_total_files"] == 240','"679145c7099c9b240474804fc64104377522ada9"']);
 must("current_carrier_paths","owned full RUNNER_TEMP siblings and no old path collision",['Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)','all(path.parent == tmp for path in paths.values())','not set(paths.values()) & set(runtime_paths().values())']);
 must("current_archive_identity","complete stable regular outer archive hashing",['stat.S_ISREG(before.st_mode)','not stat.S_ISLNK(before.st_mode)','before.st_size == pin["bytes"]','os.O_RDONLY | os.O_NOFOLLOW','count == pin["bytes"]','c._stable(os.fstat(fd)) == c._stable(before)','c._stable(path.lstat()) == c._stable(before)','sha.hexdigest() == pin["sha256"]']);
 must("validate_current_binding","exact outer raw identity and every historical custody predicate",['c.check_record(raw, p["binding"]','old_a._binding_file_records(b, "Original263", 239)','b["copied_files"] == len(files) == 239','b["missing"] == p["expected_missing"]','b["original257_complete_zip_retained"] is True','b["preserved_original_zip"] == "original/original257.zip"','b["genuine_baseline_ledger"] == t.ORIGINAL257_LEDGER']);
 must("validate_current_binding","historical one-intake and no acceptance claims",['b["current_parent_acquisitions"] == 1','b["current_parent_acquisition_count_known"] is True','b["current_parent_acquisition_upper_bound"] == 1','b["native_acceptance_claimed_by_collector"] is False','b["raw_json_reserialized"] is False']);
 must("validate_current_binding","partial ilean remains sole failed fresh diagnostic",['not set(p["expected_missing"]) & set(files)','set(t.APPLICATION_FRESH_PRODUCT_PATHS) & set(files) ==','set(CARRIER263["historical_failed_fresh_scope"]["rejected_partial_products"])']);
 must("inspect_current_carrier","complete240 names sizes and raw-byte hashes",['members = zip_members(z, 240, remaining)','set(members) == set(binding["files"]) | {"artifact-bindings.json"}','members[name].file_size == pin["bytes"]','len(small) == 238','for name in sorted(small):','data[name] = read_small_member(z, members, name, binding["files"][name], remaining)']);
 must("inspect_current_carrier","unchanged bounded outer small-member total",['sum(binding["files"][name]["bytes"] for name in small) <=','SPEC["limits"]["outer_small_members_total_bytes"]']);
 must("inspect_current_carrier","historical source/control/manifest checks stay archive-local",['c.check_record(data[name], pin, "Historical263 fixed source: " + name)','c.record(data[name])["sha256"] == digest','manifest["base_commit"] = None','manifest == CARRIER263["historical_null_manifest"]','c.check_record(data[name], pin, "Historical263 raw receipt: " + name)']);
 must("inspect_current_carrier","inner257 extraction or fresh identity joins exact same member",['extract_nested(z, members["original/original257.zip"],','old_paths["zip_name"], nested_pin, remaining)','nested = archive_identity(old_paths["zip_name"], remaining)','old_a._identity_pin(nested, "Live257") ==','old_a._identity_pin(nested_pin, "Bound257")']);
 must("inspect_current_carrier","raw239-file view has no extras symlinks or changed bytes",['not view.exists() and not view.is_symlink()','view.is_dir() and not view.is_symlink()','c.regular_bytes(view, name, len(raw)) == raw','not path.is_symlink()','actual == set(data) and len(data) == 239']);
 must("prepare_current_raw_views","only historical local selector after outer validation",['inspect_current_carrier(archive, remaining, materialize=True)','prepare_raw_views(root, runtime_paths()["zip_name"], remaining)','selection["physical_parent"] = CARRIER263["parent"]','selection["outer263"] = outer["transport"]']);
 must("authenticate_current_inputs","fresh outer validation precedes unchanged live token minting",['inspect_current_carrier(current_carrier_paths()["zip_name"], remaining, materialize=False)','authority = authenticate_inputs(root, remaining)','require_live_authority(authority)','authority["outer257"]["archive"] == outer["transport"]["retained_original257_archive"]','authority["outer263"] = outer["transport"]']);
 const addedCode=added.map(k=>f[k]).join("\n");
 ck("new layer never writes product ledger or live token",!['authority["products"] =','authority["ledger_raw"] =','"_live_authority":'].some(x=>addedCode.includes(x)));
 ck("new read-only layer has no provider/native/install calls",!/(urlopen|subprocess|Popen|requests\.|os\.system|os\.exec|exec_module)/.test(addedCode));
 for(const k of ["authority","inputs","constants"])ck("current lexical boundaries "+k,scanPythonSource(n[k].body).length===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native5-original263-carrier-component-independent-checks-v1",status:failed.length?"FAIL":"PASS_COMPONENT_ONLY_FULL_HOST_PENDING",check_count:checks.length,failed,checks,selected:pins,historical_functions_unchanged:20,added_functions:7,historical_fixed_files:49,scope:s.scope,partial_rejected:partial,provider_and_archive_operations:0,native_operations:0,source_edits:0,qualification:input.qualification};
}


function materialize263Peer(input) {
 const author=JSON.parse(input.author_input_text),j=author.inverse;
 const after=Object.fromEntries(j.files.map(f=>[f.name,f.after_source]));
 const before=Object.fromEntries(j.files.map(f=>[f.name,f.before_source]));
 const record=body=>({git_blob:gitBlob(body),bytes:utf8(body).length,sha256:sha256Text(body),body});
 const spec=JSON.parse(after["original263-carrier-spec.json"]);
 const ot=JSON.parse(before["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 const historicalFiles={};
 for(const[name,body]of Object.entries(before))if(body!=="")historicalFiles[ot.APPLICATION_PACKET+"/"+name]=body;
 for(const row of ot.APPLICATION_SOURCE_INPUTS)historicalFiles[row.canonical_path]=before[row.path.slice(ot.APPLICATION_PACKET.length+1)];
 for(const[module,body]of Object.entries(author.accepted_source_bodies))historicalFiles[ot.APPLICATION_ACCEPTED_SOURCES[module].path]=body;
 historicalFiles[ot.APPLICATION_WORKFLOW]=before["workflow.yml"];
 historicalFiles["lean/registry.d/"+ot.APPLICATION_PROJECT+".json"]=before["Registry.json"];
 for(const[path,body]of Object.entries(input.supplemental.owner_bodies))historicalFiles[path]=body;
 const fixed=Object.fromEntries(Object.keys(spec.historical_fixed_file_records).map(path=>[path,historicalFiles[path]]));
 const selectedMap={authority:"original257_authority.py",spec:"original263-carrier-spec.json",constants:"target_constants.py",inputs:"native5_inputs.py",provider:"original263-provider.json",collector:"original263-collector-summary.json"};
 const historicalMap={authority:"original257_authority.py",spec:"original257-spec.json",constants:"target_constants.py",inputs:"native5_inputs.py",null_manifest:"candidate-inputs.json"};
 const component={
  schema:"p196-native5-original263-carrier-component-peer-input-v1",
  selected:Object.fromEntries(Object.entries(selectedMap).map(([k,name])=>[k,record(after[name])])),
  historical:{...Object.fromEntries(Object.entries(historicalMap).map(([k,name])=>[k,record(before[name])])),fixed_file_bodies:fixed,whole_host_review:"16cbfc0061f0193913e2ae578c49056d9bfab72a"},
  original263_log:record(input.supplemental.original263_log),
  repair_receipt:record(author.repair.receipt.raw),
  repair_peer:record(input.supplemental.repair_peer_index),
  qualification:"Source/specification review only; exact original263 raw binding, member bytes and old raw receipts must be authenticated at runtime. No original archive or provider endpoint is read by this verifier."
 };
 return {author,inverse_text:JSON.stringify(j,null,2)+"\n",j,files:after,before,component};
}


function reviewNative5Original263Host(input) {
 const M=materialize263Peer(input),component=reviewOriginal263CarrierComponent(M.component);
 const checks=component.checks.map(x=>({name:"carrier: "+x.name,pass:x.pass})),ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const record=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 const identity=(s,p)=>{const r=record(s);return Object.entries(p).every(([k,v])=>r[k]===v);};
 const functions=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>{const e=s.indexOf('\n\nif __name__',m.index);return[m[1],s.slice(m.index,ms[i+1]?.index??(e<0?s.length:e)).trimEnd()];}));};
 const {j,files,before}=M;
 ck("final inverse exact immutable identity",gitBlob(M.inverse_text)==="e53bcf64ee8e1d5800c0a5d3e07a2b2381b8a66c");
 let stages=0,positions=0;const inverses=[];
 for(const f of j.files){
  let s=f.before_source,ok=identity(s,f.before_identity);
  for(const e of f.stages){
   ok=ok&&identity(s,e.before_identity);
   for(const p of [...e.positions].reverse()){ok=ok&&s.slice(p,p+e.before.length)===e.before;s=s.slice(0,p)+e.after+s.slice(p+e.before.length);}
   ok=ok&&identity(s,e.after_identity);stages++;positions+=e.positions.length;
  }
  ok=ok&&s===f.after_source&&identity(s,f.after_identity);
  for(const e of [...f.stages].reverse()){
   for(const p of [...e.reverse_positions].reverse()){ok=ok&&s.slice(p,p+e.after.length)===e.after;s=s.slice(0,p)+e.before+s.slice(p+e.after.length);}
   ok=ok&&identity(s,e.before_identity);
  }
  ok=ok&&s===f.before_source;ck("complete whole-file inverse "+f.name,ok);
  inverses.push({name:f.name,stages:f.stages.length,before:f.before_identity.computed_git_blob,after:f.after_identity.computed_git_blob,pass:ok});
 }
 ck("39 complete pairs 74 stages 79 positions",j.files.length===39&&stages===74&&positions===79&&j.stage_count===74&&j.position_count===79);
 ck("13 changed and26 literal files",j.files.filter(f=>f.before_source!==f.after_source).length===13&&j.files.filter(f=>f.before_source===f.after_source).length===26);
 ck("prior source author and peer preserved",j.baseline_author_index==="8c2527836c55286e05c60d557e823a72f6782cff"&&j.baseline_peer_index==="16cbfc0061f0193913e2ae578c49056d9bfab72a");
 const pins={
 "restore_inputs.py":"7f6997abfc4f4c692673186344b66712c87b5072","collect_evidence.py":"16754538e3374dc6e9a1ff8dbb622de755efd36e","candidate-inputs.json":"8824529b5c2d4caa58d2261ccb67bb1ae0feda4f","workflow.yml":"e1b003df313362fa22f6d2df550a44d56c3fb613","original257_authority.py":"388f4fc17b15e0dd8d6a5cbf604e4f13a386039d","fetch_original257.py":"cfd291ffe18bf841912041c5714997b431c3efe2","preflight.py":"90a8bad01dacb68f4684150c3fb226765ac7adfe","run_imported_audits.py":"2673fce41b573185b6a8334c31e09674d9161991","check.py":"e93fb89ea0ff962af39e5d1b9fb6884877a1cd4f","target_constants.py":"ad24237a232410fb930bd6ab94f0c413e9032e15","native5_inputs.py":"a65e9a450287491aec36f49ed0a95618532d4011"};
 for(const[name,pin]of Object.entries(pins))ck("selected current "+name,gitBlob(files[name])===pin);
 const core=files["restore_inputs.py"],cf=functions(core),oldcf=functions(before["restore_inputs.py"]),fetch=files["fetch_original257.py"],ff=functions(fetch),collector=files["collect_evidence.py"],pf=files["preflight.py"],workflow=files["workflow.yml"];
 const t=JSON.parse(files["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]),packet=t.APPLICATION_PACKET;
 const manifest=JSON.parse(files["candidate-inputs.json"]),oldManifest=JSON.parse(before["candidate-inputs.json"]),helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\n/)[1]);


 const unchanged=Object.keys(oldcf).filter(k=>cf[k]===oldcf[k]);
 ck("25 CORE functions with19 unchanged complete bodies",Object.keys(cf).length===25&&unchanged.length===19);
 for(const name of ["validate_intake","validate_current_canonical","validate_full_imported","install_exact","protect_sources","compare_protected","measured_compiler","compiler_observation_record","check_compiler_before_acquisition"])ck("unchanged substantive "+name,cf[name]===oldcf[name]);
 ck("prepare keeps complete original installation and fresh28 epoch",cf.prepare_restore_admit.replace("authority = a.authenticate_current_inputs(root, remaining)","authority = a.authenticate_inputs(root, remaining)")===oldcf.prepare_restore_admit);
 let normalizedAfter=cf.finish_after_and_check.replace("authority = a.authenticate_current_inputs(root, remaining)","authority = a.authenticate_inputs(root, remaining)");
 normalizedAfter=normalizedAfter.replace('"One complete original263 archive retains exact inner257 and all historical originals. "\n                "No failed263 product is admitted. Every original257 raw receipt is authenticated "', '"One complete original257 archive retains its accepted native2 pair, Foundation, "\n                "and all historical originals. Every original257 raw receipt is authenticated "');
 ck("after keeps complete63/current ledger/source/audit acceptance construction",normalizedAfter===oldcf.finish_after_and_check);
 ck("manifest constructor changes only physical carrier selection",cf.expected_manifest.replace('"current_acquisition_carrier": copy.deepcopy(CARRIER),','"current_acquisition_carrier": copy.deepcopy(SPEC),')===oldcf.expected_manifest);
 const expected=JSON.parse(JSON.stringify(oldManifest));
 Object.assign(expected,{restorer_source_git_blob:pins["restore_inputs.py"],targets:t.APPLICATION_SOURCE_INPUTS,source_graph:t.APPLICATION_SOURCE_GRAPH,current_acquisition_carrier:JSON.parse(files["original263-carrier-spec.json"]),helper_blobs:helpers,source_assembly_indexes:t.SOURCE_ASSEMBLY_INDEXES,source_peer_indexes:t.SOURCE_PEER_INDEXES});
 ck("complete59-field expected NULL manifest independently reconstructed",Object.keys(manifest).length===59&&eq(manifest,expected)&&manifest.base_commit===null);
 ck("26 exact helper pins and all39 concrete bodies resolve",Object.keys(helpers).length===26&&Object.entries(helpers).every(([name,pin])=>typeof files[name]==="string"&&gitBlob(files[name])===pin));
 ck("only three added carrier records",j.files.filter(f=>f.before_source==="").map(f=>f.name).sort().join("|")==="original263-carrier-spec.json|original263-collector-summary.json|original263-provider.json");
 ck("four other Lean sources and all five audits stay literal",j.files.filter(f=>f.name.startsWith("sources/")||f.name.startsWith("audits/")).every(f=>f.name.endsWith("/ZeroGapTwoElevenThreeFourIncomingProfile.lean.txt")||f.before_source===f.after_source));
 const pyNames=Object.keys(files).filter(x=>x.endsWith(".py"));
 for(const name of pyNames)ck("Python literal delimiter boundaries "+name,scanPythonSource(files[name]).length===0);
 ck("exact14 Python source boundaries checked",pyNames.length===14);
 const brokenLine='                "No failed263 product is admitted. Every original257 raw receipt is authenticated \n';
 const repairedLine=brokenLine.slice(0,-1)+'"\n';
 const brokenCore=core.replace(repairedLine,brokenLine);
 ck("negative original quote defect reproduced",gitBlob(brokenCore)==="eb40075e2e86cc7bccf5f7f7b893c9066380d807"&&scanPythonSource(brokenCore).length===1&&scanPythonSource(brokenCore)[0].line===854);
 ck("quote correction and only two binding propagations preserved",j.source_only_peer_correction.superseded_core==="eb40075e2e86cc7bccf5f7f7b893c9066380d807"&&j.source_only_peer_correction.selected_core===pins["restore_inputs.py"]&&j.source_only_peer_correction.runtime_observation===false);
 const boundaries=[];
 for(let i=0;i<5;i++){
  const src=t.APPLICATION_SOURCE_INPUTS[i],audit=t.APPLICATION_IMPORTED_AUDIT_INPUTS[i],sourceBody=files[src.path.slice(packet.length+1)],auditBody=files[audit.path.slice(packet.length+1)];
  const ep=t.APPLICATION_AUDITS[i],header=t.APPLICATION_PUBLIC_TYPES[ep],example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  const n=(s,x)=>s.split(x).length-1;
  ck("full source/imported statement "+src.module,gitBlob(sourceBody)===src.git_blob&&utf8(sourceBody).length===src.bytes&&n(sourceBody,header+" := by")===1&&gitBlob(auditBody)===audit.git_blob&&utf8(auditBody).length===audit.bytes&&audit.full_example_headers[0]===example&&n(auditBody,example+" := by")===1);
  boundaries.push({module:src.module,source:src.git_blob,audit:audit.git_blob,arguments:t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep],delimiter:" := by"});
 }
 ck("five complete endpoint arities13/9/10/17/10 sum59",eq(boundaries.map(x=>x.arguments),[13,9,10,17,10])&&boundaries.reduce((s,x)=>s+x.arguments,0)===59);
 ck("changed-mode selected only five fresh roots and two old imports",t.APPLICATION_MODULES.length===5&&t.APPLICATION_COMPILE_CLOSURE.length===7&&t.APPLICATION_ACCEPTED_MODULES.length===4);
 ck("unchanged imported runner and checker",files["run_imported_audits.py"]===before["run_imported_audits.py"]&&files["check.py"]===before["check.py"]);


 const must=(body,label,parts)=>ck(label,parts.every(x=>body.includes(x)));
 must(cf._load_local,"same outer and historical raw specs",['a.SPEC_RAW == g.a.SPEC_RAW and a.CARRIER263_RAW == g.a.CARRIER263_RAW','SPEC = a.SPEC','CARRIER = a.CARRIER263']);
 must(cf.require_bound_parent_spec,"physical parent uses saved263 metadata",['a.require_current_carrier()','g.saved_current_provider_records()']);
 must(cf.validate_acquisition,"live physical263 and logical257 receipt boundary",['a.require_live_authority(authority)','paths = a.current_carrier_paths()','old_paths = a.runtime_paths()','"parent": SPEC["parent"]','"physical_parent": CARRIER["parent"]','"outer263": authority["outer263"]','selection == expected_selection','download["parent"] == CARRIER["parent"]','download["archive"] == authority["outer263"]["archive"]']);
 must(cf.validate_acquisition,"observed one current request and transfer only",['download["archive_endpoint_request_count"] == download["archive_transfer_count"]','== download["current_parent_acquisitions"] == 1','download["old_provider_acquisitions"] == download["fresh_provider_metadata_request_count"]','download["selection"] == record(selection_raw)','0 <= download["elapsed_seconds"] <= 300','download["compiler_before_acquisition"] == compiler']);
 ck("strict raw compiler observation unchanged",functions(before["fetch_original257.py"]).require_preacquisition_compiler===ff.require_preacquisition_compiler);
 ck("historical257 saved metadata validation unchanged",functions(before["fetch_original257.py"]).saved_provider_records===ff.saved_provider_records);
 must(ff._archive_response,"only physical263 request no token on object-store redirect",['CARRIER["parent"]["artifact"]["archive_download_url"]','"Authorization": "Bearer " + token','if error.code != 302:','urllib.request.Request(location, headers={"User-Agent": "p196-native5-data-intake"})']);
 ck("one endpoint invocation with no retry",fetch.split("_archive_response(token)").length-1===2&&!/retry|while .*response/.test(ff.main));
 ck("compiler and saved metadata checks before request",ff.main.indexOf("require_preacquisition_compiler")<ff.main.indexOf("_archive_response(token)")&&ff.main.indexOf("saved_current_provider_records")<ff.main.indexOf("_archive_response(token)"));
 must(ff.main,"counter persisted before single request",['receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1','write_receipt(receipt_path, receipt)\n        response = _archive_response(token)']);
 must(ff.main,"bounded outer hash then unchanged local authority views",['time.monotonic() - started <= 300','total <= parent["artifact"]["bytes"]','total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"]','partial.replace(archive)','selection = a.prepare_current_raw_views(root, archive, remaining)','receipt["outer263"] = selection["outer263"]']);
 must(ff.main,"failed transport retains actual diagnostic paths",['"status": "FAILED_CLOSED"','"complete_outer_archive_present"','"partial_outer_archive_present"','"acceptance_claimed": False']);
 must(collector,"unknown or measured counter remains explicit",['CURRENT_ACQUISITIONS = None','type(count) is int and count in (0, 1)','CURRENT_ACQUISITIONS = count']);
 ck("counter and compiler retained before archive hashing",collector.indexOf('("acquisition_accounting"')<collector.indexOf('("whole_original_archive"')&&collector.indexOf('("raw_compiler_observations"')<collector.indexOf('("whole_original_archive"'));
 must(collector,"early unverified hardlink survives failed hashing",['os.link(source, target, follow_symlinks=False)','UNVERIFIED[diagnostic_name] = {','"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"','identity = a.current_archive_identity(target, remaining)','FILES["original/original263.zip"] = identity','UNVERIFIED.pop(diagnostic_name)']);
 const cc=functions(collector);
 ck("archive early link then hash then promotion",cc.preserve_archive.indexOf("target = link_before_hash(archive, name)")<cc.preserve_archive.indexOf("a.current_archive_identity(target, remaining)")&&cc.preserve_archive.indexOf("a.current_archive_identity(target, remaining)")<cc.preserve_archive.indexOf("promote(target, name, identity, True)"));
 must(cc.preserve_archive,"partial bytes survive and full promotion requires actual identity",['target = link_before_hash(partial, name)','size == CARRIER["parent"]["artifact"]["bytes"] and sha.hexdigest() == CARRIER["parent"]["artifact"]["sha256"]','promote(target, name, identity, complete)']);
 must(collector,"one whole263 carrier no failed fresh admission",['"preserved_original_zip": "original/original263.zip" if ARCHIVE_COMPLETE else None','"retained_original257_member_in_outer": "original/original257.zip"','"failed263_complete_fresh_sets_reused": 0','"failed263_partial_products_admitted": 0']);
 ck("no duplicated whole257 output archive",!collector.includes('FILES["original/original257.zip"]')&&!collector.includes('output_path("original/original257.zip")'));
 must(cc.preserve_current_carrier_view,"separate exact239-file raw failed263 view",['binding = a.validate_current_binding(raw)','set(binding["files"]) - {"original/original257.zip"}','len(wanted) == 239','"original263-raw/"']);
 must(cc.preserve_current,"complete owner source closure and current receipts retained",['names.update(c.source_path(module) for module in entry["modules"])','[*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]','names.update(c.build_paths(module))','"-check-failure.json"']);
 must(cc.main,"complete diagnostic binding without invented count",['"current_parent_acquisitions": CURRENT_ACQUISITIONS','"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None','actual == set(FILES) | set(UNVERIFIED) | {"artifact-bindings.json"}','"raw_json_reserialized": False']);


 const workflowPins=JSON.parse(workflow.match(/pins = (\{[\s\S]*?\n          \})/)[1]);
 ck("all27 workflow pins match26 helpers and current CORE",Object.keys(workflowPins).length===27&&eq(workflowPins,{"restore_inputs.py":pins["restore_inputs.py"],...helpers})&&Object.entries(workflowPins).every(([name,pin])=>gitBlob(files[name])===pin));
 const sparse=workflow.match(/sparse-checkout: \|\n([\s\S]*?)      - name:/)[1].trim().split("\n").map(x=>x.trim());
 const oldSparse=before["workflow.yml"].match(/sparse-checkout: \|\n([\s\S]*?)      - name:/)[1].trim().split("\n").map(x=>x.trim());
 ck("same7 sparse patterns retain wholelean/tools",eq(sparse,oldSparse)&&sparse.includes("/lean/")&&sparse.includes("/tools/")&&sparse.length===7);
 ck("resource limits and canonical command unchanged",eq(workflow.match(/(timeout \d+|ulimit -[tv] \d+|timeout-minutes: \d+)/g),before["workflow.yml"].match(/(timeout \d+|ulimit -[tv] \d+|timeout-minutes: \d+)/g))&&workflow.match(/timeout 1800[^\n]+/)[0]===before["workflow.yml"].match(/timeout 1800[^\n]+/)[0]);
 must(workflow,"attempt1 source syntax and boundmanifest gates before intake",['assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','ast.parse(raw.decode("utf-8"), filename=name)','assert manifest == t.expected_manifest','assert parent["artifact"]["id"] == 17920396111']);
 const compilerPos=workflow.indexOf("restore_inputs.py check_compiler"),fetchPos=workflow.indexOf("timeout 300 python3 -B "+packet+"/fetch_original257.py"),restorePos=workflow.indexOf("restore_inputs.py prepare_restore_admit"),nativePos=workflow.indexOf("timeout 1800 python3 -B tools/verify.py");
 ck("strict compiler then sole263 fetch then restore then native order",compilerPos>0&&compilerPos<fetchPos&&fetchPos<restorePos&&restorePos<nativePos);
 ck("one provider-token step only",workflow.split("GH_TOKEN:").length-1===1&&workflow.split("fetch_original257.py\n").length-1===1);
 must(workflow,"serial limits and always-retain outputs unchanged",['LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','cancel-in-progress: false','timeout-minutes: 60','include-hidden-files: true','compression-level: 0']);
 ck("collector and upload both always run",workflow.split("if: always()").length-1===2);
 must(pf,"exact8 path clean activation and source copies",['assert changed == exact_paths','assert len(exact_paths) == 8','assert len(fresh_paths) == 6','assert old_manifest == comparison','assert t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")']);
 must(pf,"all registered old owner sources preserved without extra builds",['for module in entry["modules"]:','assert git("rev-parse", base + ":" + path) == t.git_blob(current)','assert not (root / path).exists() and not (root / path).is_symlink()']);
 const exportSet=new Set([...Object.keys(t),...Object.keys(cf),"git_blob","record","parse_json","source_path","build_paths","require","SPEC","CARRIER","HELPER_BLOBS"]);
 const apiMap={};
 for(const name of ["preflight.py","run_imported_audits.py","check.py"]){const names=[...new Set([...files[name].matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();apiMap[name]=names;ck("concrete CORE consumer APIs "+name,names.every(x=>exportSet.has(x)));}
 const paths=new Set(Object.keys(files).map(n=>packet+"/"+n));
 for(const r of [...t.APPLICATION_SOURCE_INPUTS,...Object.values(t.APPLICATION_ACCEPTED_SOURCES)])paths.add(r.canonical_path??r.path);
 for(const owner of t.APPLICATION_OWNER_PINS){
  paths.add(owner.path);const obj=JSON.parse(input.supplemental.owner_bodies[owner.path]),entry=owner.central?obj.projects[owner.project]:obj[owner.project];
  ck("current owner exact pin and selected subset "+owner.path,gitBlob(input.supplemental.owner_bodies[owner.path])===owner.git_blob&&owner.modules.every(x=>entry.modules.includes(x)));
  for(const m of entry.modules)paths.add("lean/"+m.replaceAll(".","/")+".lean");
 }
 for(const p of [...t.CONTROLS,t.APPLICATION_WORKFLOW,"lean/registry.d/"+t.APPLICATION_PROJECT+".json",".github/workflows/verify.yml","AGENTS.md"])paths.add(p);
 const covered=p=>sparse.some(s=>s==="**/AGENTS.md"?p.endsWith("/AGENTS.md")||p==="AGENTS.md":s.endsWith("/")?p.startsWith(s.slice(1)):p===s.slice(1));
 ck("all exact77 mandatory source paths covered",paths.size===77&&[...paths].every(covered));
 const ownerClock=JSON.parse(input.supplemental.owner_bodies["lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json"]);
 ck("complete18-module Clock owner kept unchanged",Object.values(ownerClock)[0].modules.length===18);
 ck("author input verifier and527 result identities exact",gitBlob(input.author_input_text)==="f4c629a8b6085d9d378201f24fedc8630a1b702f"&&gitBlob(input.author_verifier_text)==="7e006cdb7ac24dc069369f0d3befc1aaab64dbac"&&gitBlob(input.author_checks_text)==="870030ce66450aa143f2c8783ca24ac404eaba9a");
 const authorResult=new Function(input.author_verifier_text+";return verifyNative5Original263Successor;")()(M.author);
 ck("author527 reproduced byte-exactly",JSON.stringify(authorResult,null,2)+"\n"===input.author_checks_text&&authorResult.passed===527&&authorResult.failed===0);

 const contract=JSON.parse(input.author_contract_text),authorIndex=JSON.parse(input.author_index_text);
 ck("final author contract/index exact identities",gitBlob(input.author_contract_text)==="4c60879c270261d4f1141454e297de8ea48db097"&&gitBlob(input.author_index_text)==="cadc1a251dff68b9b588f2b891a36a303120de98");
 const selectedMap={core:"restore_inputs.py",authority:"original257_authority.py",fetch:"fetch_original257.py",collector:"collect_evidence.py",preflight:"preflight.py",manifest:"candidate-inputs.json",workflow:"workflow.yml",constants:"target_constants.py",inputs:"native5_inputs.py"};
 ck("final metadata binds every selected current body",eq(contract.selection,authorIndex.selected)&&Object.entries(selectedMap).every(([k,name])=>contract.selection[k]===gitBlob(files[name])));
 ck("contract full targets headers results and import graph exact",eq(contract.targets,t.APPLICATION_SOURCE_INPUTS)&&eq(contract.literal_public_headers,t.APPLICATION_PUBLIC_TYPES)&&eq(contract.literal_results,t.APPLICATION_RESULT_TYPES)&&eq(contract.source_graph,t.APPLICATION_SOURCE_GRAPH)&&eq(contract.compile_closure,t.APPLICATION_COMPILE_CLOSURE));
 ck("author publication39 exact file records and NULL base",authorIndex.source_files.length===39&&authorIndex.source_files.every(r=>r.path===packet+"/"+r.name&&identity(files[r.name],{bytes:r.bytes,computed_git_blob:r.git_blob,sha256:r.sha256}))&&authorIndex.base_commit===null);
 const activation=[...t.APPLICATION_SOURCE_INPUTS.map(r=>({path:r.canonical_path,git_blob:r.git_blob,change:"ADD"})),{path:"lean/registry.d/"+t.APPLICATION_PROJECT+".json",git_blob:gitBlob(files["Registry.json"]),change:"ADD"},{path:packet+"/candidate-inputs.json",git_blob:null,template_git_blob:pins["candidate-inputs.json"],change:"MODIFY_ONLY_BASE_COMMIT"},{path:t.APPLICATION_WORKFLOW,git_blob:pins["workflow.yml"],change:"ADD_EXACT_PACKET_WORKFLOW"}];
 ck("complete8-path activation and current ledger policy exact",eq(authorIndex.exact_activation,activation)&&eq(contract.workflow.activation,activation)&&eq(contract.ledger.before,t.ORIGINAL257_LEDGER)&&eq(contract.ledger.actual_native2_keys_retained,t.NATIVE2_RETAINED_KEYS)&&contract.ledger.foundation_key_stays_absent===true);

 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native5-original263-whole-independent-review-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,failed,checks,selected:pins,inverses,source_boundaries:boundaries,manifest_fields:Object.keys(manifest).length,helper_count:Object.keys(helpers).length,workflow_pins:Object.keys(workflowPins).length,core_functions:Object.keys(cf).length,unchanged_core_functions:unchanged,authority_component_checks:component.check_count,core_consumer_apis:apiMap,core_consumer_reference_count:Object.values(apiMap).reduce((n,x)=>n+x.length,0),current_paths:[...paths].sort(),sparse_patterns:sparse,scope:{files:39,changed:13,literal:26,stages,positions,fresh_builds:5,FIRST:5,full:5,arguments:59,retained:28,final:63,activation_paths:8},source_only_correction:{old_core:"eb40075e2e86cc7bccf5f7f7b893c9066380d807",selected_core:pins["restore_inputs.py"],one_closing_quote:true,manifest_and_workflow_pin_only:true},author_reproduced:527,operations:{python:0,lean:0,provider:0,archive:0,refs:0,source_edits:0},qualification:"Complete source/interface/inverse review only. Actual263 binding and all member bytes still require the single root-owned future intake. No failed263 product or acceptance is admitted. Same current257 ledger and28 products remain baseline; only five actual FIRST keys may be added after successful current execution."};
}
