/* Data5-only byte transformation, bound to the completed original module failure.
   The historical Data4 program is neither executed nor changed. No I/O or proof action. */
function Data5ByteTools(H) {
  "use strict";
  function need(ok, message) { if (!ok) throw new Error(message); }
  function bytes(text) { return Uint8Array.from(H.utf8(text)); }
  function same(a, b) { if (a.length !== b.length) return false; for (let i=0;i<a.length;i++) if(a[i]!==b[i]) return false; return true; }
  function concat(parts) { const n=parts.reduce((s,x)=>s+x.length,0), out=new Uint8Array(n); let p=0; for(const x of parts){out.set(x,p);p+=x.length;} return out; }
  function at(raw, pattern, p) { if(p<0||p+pattern.length>raw.length)return false; for(let j=0;j<pattern.length;j++)if(raw[p+j]!==pattern[j])return false;return true; }
  function occurrences(raw, pattern) { const out=[]; for(let i=0;i+pattern.length<=raw.length;i++)if(raw[i]===pattern[0]&&at(raw,pattern,i))out.push(i);return out; }
  function ascii(raw) { for(const x of raw)need(x<128,"Non-ASCII constructor or template"); let out="";for(let p=0;p<raw.length;p+=8192)out+=String.fromCharCode(...raw.subarray(p,Math.min(p+8192,raw.length)));return out; }
  function text(raw) {
    const pieces=[], units=[]; let i=0;
    function push(v){units.push(v);if(units.length>=8192){pieces.push(String.fromCharCode(...units));units.length=0;}}
    while(i<raw.length){
      const a=raw[i++];let cp,n,min;
      if(a<128){push(a);continue;}
      if(a>=0xC2&&a<=0xDF){cp=a&31;n=1;min=0x80;}
      else if(a>=0xE0&&a<=0xEF){cp=a&15;n=2;min=0x800;}
      else if(a>=0xF0&&a<=0xF4){cp=a&7;n=3;min=0x10000;}
      else throw new Error("Invalid UTF8 leading byte");
      need(i+n<=raw.length,"Truncated UTF8");
      for(let j=0;j<n;j++){const b=raw[i++];need((b&0xC0)===0x80,"Invalid UTF8 continuation");cp=(cp<<6)|(b&63);}
      need(cp>=min&&cp<=0x10FFFF&&!(cp>=0xD800&&cp<=0xDFFF),"Noncanonical UTF8");
      if(cp<0x10000)push(cp);else{cp-=0x10000;push(0xD800+(cp>>10));push(0xDC00+(cp&1023));}
    }
    if(units.length)pieces.push(String.fromCharCode(...units));
    return pieces.join("");
  }
  function pin(raw) {
    return {git_blob:H.sha1(concat([bytes("blob "+raw.length+"\0"),raw])),bytes:raw.length,sha256:H.sha256(raw)};
  }
  function parsePages(raw) {
    let cursor=0;
    function ws(){while(cursor<raw.length&&(raw[cursor]===32||raw[cursor]===9||raw[cursor]===10||raw[cursor]===13))cursor++;}
    function literal(s){ws();const p=bytes(s);need(at(raw,p,cursor),"Expected constructor token "+s);cursor+=p.length;}
    function numeral(){ws();const begin=cursor;while(cursor<raw.length&&raw[cursor]>=48&&raw[cursor]<=57)cursor++;need(cursor>begin,"Expected untouched decimal token");return [begin,cursor];}
    function parse(depth){
      need(depth<=64,"Constructor depth exceeds64");ws();const start=cursor;literal("(");ws();
      let tag;if(at(raw,bytes(".leaf"),cursor)){tag="leaf";cursor+=5;}else if(at(raw,bytes(".split"),cursor)){tag="split";cursor+=6;}else throw new Error("Expected Pages constructor");
      const key=numeral();
      if(tag==="leaf"){const value=numeral();literal(")");return{start,end:cursor,leaves:1,height:1,tag,key,value};}
      const left=parse(depth+1),right=parse(depth+1);literal(")");
      return{start,end:cursor,leaves:left.leaves+right.leaves,height:1+Math.max(left.height,right.height),tag,key,left,right};
    }
    const root=parse(1);ws();need(cursor===raw.length,"Trailing Pages input");return root;
  }
  function pageRegion(raw,name){
    const endings={rankPages:"\ndef rawRank ",keepPages:"\ndef keptPages ",keptPages:"\ndef kept "};
    need(Object.prototype.hasOwnProperty.call(endings,name),"Only original three Pages declarations");
    const marker=bytes("def "+name+" : Pages :="),a=occurrences(raw,marker),b=occurrences(raw,bytes(endings[name]));
    need(a.length===1&&b.length===1,"Unique original Pages boundaries");const begin=a[0]+marker.length;
    need(b[0]>begin,"Ordered Pages boundaries");return{declaration_start:a[0],begin,end:b[0]};
  }
  function constructorLine(raw){
    need(at(raw,bytes("\n  ("),0)&&raw.length>=4&&raw[raw.length-2]===41&&raw[raw.length-1]===10,"Original constructor whitespace");
    let lines=0;for(const b of raw)if(b===10)lines++;need(lines===2,"One original constructor line");
    for(const b of raw)need(b<128,"ASCII constructor expression");
    return{line:raw.subarray(1,raw.length-1),line_start:1};
  }
  function collect(root,limit=1024){const out=[];function visit(n){if(n.leaves<=limit)out.push(n);else{need(n.tag==="split","Large node must split");visit(n.left);visit(n.right);}}visit(root);return out;}
  function declarations(raw){
    const marker=bytes("def "),found=[];
    for(const i of occurrences(raw,marker)){if(i!==0&&raw[i-1]!==10)continue;let j=i+marker.length;const begin=j;while(j<raw.length&&((raw[j]>=65&&raw[j]<=90)||(raw[j]>=97&&raw[j]<=122)||(raw[j]>=48&&raw[j]<=57)||raw[j]===95))j++;
      need(j>begin,"Declaration name");let lineEnd=j;while(lineEnd<raw.length&&raw[lineEnd]!==10)lineEnd++;found.push({name:ascii(raw.subarray(begin,j)),start:i,header_end:lineEnd});}
    for(let i=0;i<found.length;i++)found[i].end=i+1<found.length?found[i+1].start:raw.length;
    return found;
  }
  return{need,bytes,same,concat,at,occurrences,ascii,text,pin,parsePages,pageRegion,constructorLine,collect,declarations};
}

function Data5PartitionV1(H) {
  "use strict";
  const U=Data5ByteTools(H),need=U.need;
  const FIXED_SPEC={"git_blob":"7319b00c1667a09fcadb37da5901ebe147d4794c","bytes":42077,"sha256":"21b72b0abab8d5185d49f1ca27f0400669e897596b056f1319b0339bb8979c7a"},FIXED_SOURCE={"git_blob":"39e4b09dc2a1f8ca2b36f53c14c15f08c2b34df2","bytes":3942107,"sha256":"b16b3690bc84c84210669993d6255e5f5d8210fc29eab92f05a6d01430966e9a"},FIXED_FAILURE_INPUTS={"MANIFEST.json":{"git_blob":"a68cf68627eeec7e72287d4fc2c15080a3bb51c1","bytes":4948,"sha256":"a9ad0910bd95854a2ee7e1df64aa271e44a0f477025f6849502d76989c28793e"},"BOOTSTRAP.json":{"git_blob":"a34120e9505f6f296970c3c40ef294c22abb52d9","bytes":727,"sha256":"c7b42641ce21eb711224dfc4424b674392725909cc53df71506274ebab5d1ad9"},"JOB.json":{"git_blob":"8932328eb0bae90500dc61148d78df1025cd2580","bytes":261,"sha256":"6e3afbe9505792ce856f95024ad1ba624d73fe0284e7321f0fd0a88644c12e6f"},"NATIVE_PLAN.json":{"git_blob":"b1833ce18a3c124ec844223b62c865e47f07e913","bytes":1934,"sha256":"2d615de330f75edb038ef3ee0b7e85bcbb55fd5bb7017eead2efd7362277a45a"},"RESTORE_RECEIPT.json":{"git_blob":"8ff1d320d9f1adb5420b9eb7c32919f80b5fb86e","bytes":650977,"sha256":"27eedc77142c0bf3c583166ed7fa86afa4fef3c46baf2b49d57df649f3959872"},"RUNTIME.json":{"git_blob":"d9c4236f4a14412a22882a671e43dd5ea2dc9430","bytes":874,"sha256":"506e5c3086115560da9eff5f66056f58668c8b75be4e284e5a3b0f61b8870de9"},"SCOPE.json":{"git_blob":"c0196e72d9390f16cb2f9eb84c1cbdcbd0eb8f02","bytes":131,"sha256":"e3b1d64fe634b2d8bf120a3305aa896179d8bd982ae8567569cac67268f33615"},"SUMMARY.json":{"git_blob":"e42c96c4f691432d7e9b9fad08bbdf456e54df57","bytes":516,"sha256":"3baecd04d4dc03f6d636684013440e45db16ae84993ba74fd1ad57cb1b68c7a3"},"evidence/RankDataRecoveredDepth5/hosted01/RESULT.json":{"git_blob":"90c8c629cb1f16807dda4fe6976fed613292e4f9","bytes":1523,"sha256":"7cd6507ddfe654f7c4b65d2371ee23b978663fc0cec50191b185ba82a0471bac"},"evidence/RankDataRecoveredDepth5/hosted01/strict-build.json":{"git_blob":"c86c462d08533549c77fafc486904741cf5c37d0","bytes":835,"sha256":"4cae228e4842868410336294ddc1bc467064039359c28a11afe5db790209b6d5"},"evidence/RankDataRecoveredDepth5/hosted01/strict-build.log":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}};
  const MODULE="P196.NeutralNineCap.RankDataRecovered.Depth5",NS="NeutralNineCap.RankDataRecovered.Depth5PartitionV1";
  const BASE=U.bytes("import P196.PackedRankData\n"),EXPECTED_NAMES=["n","k","rankPages","rawRank","rawOut","keepPages","keptPages","kept","candidateLookup"];
  function canonical(x){return Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);}
  function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
  function exactPin(raw,pin,label){need(eq(U.pin(raw),pin),"Exact frozen bytes required: "+label);}
  function validateInputs(originalText,specText,evidence){
    const original=U.bytes(originalText);exactPin(original,FIXED_SOURCE,"original Data5");exactPin(U.bytes(specText),FIXED_SPEC,"Data5 specification");
    const spec=JSON.parse(specText),parsed={};
    need(spec.module===MODULE&&spec.helper_namespace===NS&&spec.constructor_threshold===1024&&spec.chunk_module_count===44,"Fixed Data5 profile");
    need(eq(Object.keys(evidence).sort(),Object.keys(FIXED_FAILURE_INPUTS).sort()),"Exactly the frozen evidence inputs");
    for(const [name,pin] of Object.entries(FIXED_FAILURE_INPUTS)){need(typeof evidence[name]==="string","Complete evidence text");exactPin(U.bytes(evidence[name]),pin,name);parsed[name]=name.endsWith(".json")?JSON.parse(evidence[name]):evidence[name];}
    const m=parsed["MANIFEST.json"],r=parsed["evidence/RankDataRecoveredDepth5/hosted01/RESULT.json"],s=parsed["evidence/RankDataRecoveredDepth5/hosted01/strict-build.json"],n=parsed["NATIVE_PLAN.json"],rest=parsed["RESTORE_RECEIPT.json"],b=parsed["BOOTSTRAP.json"];
    need(r.module===MODULE&&eq(r.source,FIXED_SOURCE)&&r.status==="STRICT_BUILD_FAILED_NO_ACCEPTANCE","Only the failed original Data5");
    need(r.stages.length===1&&eq(r.stages[0],s)&&s.stage==="strict-build"&&s.status==="FAILED"&&s.exit_code===-9&&s.wall_timeout===false,"Completed failed strict stage");
    need(r.object===undefined&&r.endpoint_axioms===undefined&&s.log_bytes===0,"No accepted/replay-only object or invented diagnostic");
    need(eq(s.limits,{as_bytes:8589934592,cpu_seconds:1200,cpus:1,wall_seconds:1260}),"Original limits");
    need(m.group==="frontier"&&m.sequence===1&&m.summary.results.length===1&&m.summary.results[0].module===MODULE&&m.summary.results[0].status===r.status,"Actual module publication");
    need(!m.files.some(f=>/^new_objects\/|^diagnostic_objects\/|official-same-object-replay|imported-endpoint-audit|ImportedAudit\.lean/.test(f.relative)),"No later gate or object");
    need(r.plan_sha256===FIXED_FAILURE_INPUTS["NATIVE_PLAN.json"].sha256&&r.restoration_sha256===FIXED_FAILURE_INPUTS["RESTORE_RECEIPT.json"].sha256,"Original digest links");
    need(n.modules.length===3&&n.modules[0].module===MODULE&&eq(n.modules[0].source_pin,FIXED_SOURCE)&&eq(n.modules.slice(1),spec.protected_other_sources),"Protect Data6/7");
    need(rest.module_count===572&&rest.file_count===1144&&!rest.files.some(f=>f.module===MODULE||f.module.startsWith("P196."+NS+".")),"Target is not an admitted provider");
    for(const dep of spec.actual_dependency_scope.accepted_pair){const row=rest.files.find(f=>f.relative===dep.relative);need(row&&Object.keys(dep).every(k=>eq(dep[k],row[k])),"Exact PackedRankData pair");}
    need(eq(spec.actual_dependency_scope.imports,["P196.PackedRankData"])&&spec.actual_dependency_scope.invented_blocked_consumer_records===false,"Actual dependency scope");
    need(b.run_id==="52481957259"&&b.run_attempt===1&&b.workflow_commit==="8a7f689315673a4590ab9e5dc02cfe8ef39200c0","Frozen invocation");
    need(spec.actual_terminal_module_failure.whole_job_status==="CONTINUING_NOT_CLAIMED_TERMINAL","Module failure is not whole-job termination");
    need(U.at(original,BASE,0)&&U.occurrences(original,U.bytes(NS)).length===0&&eq(U.declarations(original).map(d=>d.name),EXPECTED_NAMES),"Original interface and fresh helpers");
    return{original,spec};
  }
  function descriptors(spec){const rows=[];for(const t of spec.terms){need(t.chunks.length===t.chunk_count,"Exact term inventory");for(let i=0;i<t.chunks.length;i++){const o=t.chunks[i];need(o.ordinal===i,"Ordered chunks");const ns=NS+"."+t.helper_label+String(i).padStart(3,"0"),module="P196."+ns;rows.push({term:t.name,ordinal:i,module,namespace:ns,reference:"_root_."+ns+".pages",relative:module.replace(/\./g,"/")+".lean",observed:o});}}need(rows.length===44&&new Set(rows.map(r=>r.module)).size===44,"Exactly44 helpers");return rows;}
  function header(r){return U.bytes("import P196.PackedRankData\n\n/-! Exact constructor subtree of the original failed Depth5 literal. Definition only. -/\nnamespace "+r.namespace+"\nopen P196.PackedRankData\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\n\ndef pages : Pages :=\n  ");}
  function footer(r){return U.bytes("\n\nend "+r.namespace+"\n");}
  function imports(rows){return U.bytes(rows.map(r=>"import "+r.module+"\n").join(""));}
  function references(raw,rows){const seen=[];for(const row of rows)for(const p of U.occurrences(raw,U.bytes(row.reference)))seen.push({position:p,row});seen.sort((a,b)=>a.position-b.position);need(U.occurrences(raw,U.bytes("_root_."+NS+".")).length===seen.length,"No unrecognized helper reference");return seen;}

  function inverseSources(sources,spec,original){
    const rows=descriptors(spec),facadePath=MODULE.replace(/\./g,"/")+".lean",expected=rows.map(r=>r.relative).concat([facadePath]);
    need(eq(Object.keys(sources).sort(),expected.slice().sort()),"Exactly44 helpers and the original-name facade");
    const bodies=new Map();
    for(const row of rows){
      need(typeof sources[row.relative]==="string","Actual emitted helper text");
      const raw=U.bytes(sources[row.relative]),h=header(row),f=footer(row);
      need(U.at(raw,h,0)&&U.at(raw,f,raw.length-f.length)&&raw.length>h.length+f.length,"Exact transparent helper template");
      const body=raw.subarray(h.length,raw.length-f.length),node=U.parsePages(body),o=row.observed;
      need(node.start===0&&node.end===body.length&&node.leaves===o.leaf_count&&node.leaves<=1024,"One complete inventoried subtree");
      need(body.length===o.subtree_bytes&&H.sha256(body)===o.subtree_sha256,"Unchanged helper constructor bytes");
      bodies.set(row.reference,body);
    }
    const facade=U.bytes(sources[facadePath]),added=imports(rows);
    need(U.at(facade,U.concat([BASE,added]),0)&&U.occurrences(facade,added).length===1,"One exact ordered helper import block");
    let restored=U.concat([BASE,facade.subarray(BASE.length+added.length)]);
    const found=references(restored,rows);
    need(eq(found.map(x=>x.row.reference),rows.map(x=>x.reference)),"Exactly one ordered use per helper");
    for(const term of spec.terms.slice().reverse()){
      const region=U.pageRegion(restored,term.name),expr=restored.subarray(region.begin,region.end),wanted=rows.filter(r=>r.term===term.name),used=references(expr,rows);
      need(eq(used.map(x=>x.row.reference),wanted.map(x=>x.reference)),"Helpers confined to their original term");
      let cursor=0;const parts=[];
      for(const x of used){const ref=U.bytes(x.row.reference);need(cursor<=x.position,"Ordered inverse references");parts.push(expr.subarray(cursor,x.position),bodies.get(x.row.reference));cursor=x.position+ref.length;}
      parts.push(expr.subarray(cursor));const expanded=U.concat(parts),root=U.parsePages(expanded),line=U.constructorLine(expanded);
      need(root.start===3&&root.end===expanded.length-1&&line.line.length===term.term_bytes&&H.sha256(line.line)===term.term_sha256,"Exact original constructor line after expansion");
      restored=U.concat([restored.subarray(0,region.begin),expanded,restored.subarray(region.end)]);
    }
    need(references(restored,rows).length===0,"No helper reference remains");
    need(restored.length===FIXED_SOURCE.bytes&&H.sha256(restored)===FIXED_SOURCE.sha256&&U.same(restored,original),"Complete byte-identical original UTF8 source");
    return{bytes:restored.length,sha256:FIXED_SOURCE.sha256,original_byte_equal:true,all44_actual_helper_bodies_checked:true};
  }
  function generate(originalText,specText,evidence){
    const {original,spec}=validateInputs(originalText,specText,evidence),rows=descriptors(spec),sources=Object.create(null),bindings=[],replacements=[];
    for(const term of spec.terms){
      const region=U.pageRegion(original,term.name),expr=original.subarray(region.begin,region.end),root=U.parsePages(expr),line=U.constructorLine(expr),pieces=U.collect(root,1024),selected=rows.filter(r=>r.term===term.name);
      need(region.begin===term.original_expression_start_byte&&region.end===term.original_expression_end_byte&&region.declaration_start===term.declaration_start_byte,"Global UTF8 byte spans");
      need(root.start===3&&root.end===expr.length-1&&root.leaves===term.constructor_leaves&&root.height===term.max_constructor_depth&&line.line.length===term.term_bytes,"Exact original constructor shape");
      need(pieces.length===selected.length&&pieces.reduce((n,x)=>n+x.leaves,0)===root.leaves,"Complete disjoint constructor cover");
      let cursor=0;const parts=[];
      for(let i=0;i<pieces.length;i++){
        const n=pieces[i],row=selected[i],o=row.observed,body=expr.subarray(n.start,n.end);
        need(cursor<=n.start&&n.start<n.end&&n.end<=expr.length,"Ordered disjoint original slices");
        need(n.start===o.original_expression_start_byte&&n.end===o.original_expression_end_byte&&n.start-1===o.original_line_start_byte&&n.end-1===o.original_line_end_byte,"Expression and line byte spans");
        need(region.begin+n.start===o.original_source_start_byte&&region.begin+n.end===o.original_source_end_byte&&n.leaves===o.leaf_count&&n.leaves-1===o.split_count&&body.length===o.subtree_bytes&&H.sha256(body)===o.subtree_sha256,"Independent frozen original subtree");
        const ref=U.bytes(row.reference),h=header(row),f=footer(row),output=U.concat([h,body,f]);
        parts.push(expr.subarray(cursor,n.start),ref);cursor=n.end;
        need(sources[row.relative]===undefined,"Unique helper output");
        const text=U.text(output);need(U.same(U.bytes(text),output),"Exact UTF8 output serialization");sources[row.relative]=text;
        bindings.push({module:row.module,relative:row.relative,namespace:row.namespace,term:term.name,ordinal:row.ordinal,original_source_start_byte:region.begin+n.start,original_source_end_byte:region.begin+n.end,subtree_bytes:body.length,subtree_sha256:o.subtree_sha256,constructor_leaves:n.leaves,constructor_splits:n.leaves-1,helper_body_start_byte:h.length,helper_body_end_byte:h.length+body.length,source_pin:U.pin(output),facade_reference:row.reference,transparent:true,public:true,endpoints:[]});
      }
      parts.push(expr.subarray(cursor));const replacement=U.concat(parts);
      need(U.occurrences(replacement,U.bytes(".split")).length===term.remaining_root_splits,"Unchanged upper constructor skeleton");
      replacements.push({begin:region.begin,end:region.end,bytes:replacement});
    }
    let cursor=0;const parts=[];
    for(const r of replacements){need(cursor<=r.begin,"Ordered original declaration regions");parts.push(original.subarray(cursor,r.begin),r.bytes);cursor=r.end;}
    parts.push(original.subarray(cursor));let facade=U.concat(parts);facade=U.concat([BASE,imports(rows),facade.subarray(BASE.length)]);
    const facadePath=MODULE.replace(/\./g,"/")+".lean",facadeText=U.text(facade);need(U.same(U.bytes(facadeText),facade),"Exact facade UTF8");
    sources[facadePath]=facadeText;
    for(const binding of bindings){const hits=U.occurrences(facade,U.bytes(binding.facade_reference));need(hits.length===1,"Single exact facade reference");binding.facade_reference_start_byte=hits[0];binding.facade_reference_end_byte=hits[0]+U.bytes(binding.facade_reference).length;}
    const od=U.declarations(original),fd=U.declarations(facade);
    need(eq(fd.map(x=>x.name),EXPECTED_NAMES),"No dropped or added public facade definitions");
    const headers=[];
    for(const before of od){const after=fd.find(x=>x.name===before.name);need(U.same(original.subarray(before.start,before.header_end),facade.subarray(after.start,after.header_end)),"Byte-identical public header "+before.name);headers.push(before.name);}
    const accessors=[];
    for(const a of spec.unchanged_public_accessors){const before=od.find(x=>x.name===a.name),after=fd.find(x=>x.name===a.name),old=original.subarray(before.start,before.end),now=facade.subarray(after.start,after.end);need(U.same(old,now)&&old.length===a.bytes&&H.sha256(old)===a.sha256,"Byte-identical full accessor "+a.name);accessors.push({name:a.name,bytes:old.length,sha256:a.sha256,original_start_byte:before.start,original_end_byte:before.end,facade_start_byte:after.start,facade_end_byte:after.end});}
    for(const text of Object.values(sources))need(!/#print|axiom |sorry|admit|opaque |unsafe /.test(text),"Definition-only transparent source");
    const inverse=inverseSources(sources,spec,original);
    const modules=rows.map(row=>({module:row.module,relative:row.relative,source_pin:bindings.find(b=>b.module===row.module).source_pin,imports:["P196.PackedRankData"],endpoints:[],definition_only:true}));
    modules.push({module:MODULE,relative:facadePath,source_pin:U.pin(facade),imports:["P196.PackedRankData",...rows.map(r=>r.module)],endpoints:[],definition_only:true});
    Object.freeze(sources);
    return{sources,modules,bindings,public_headers_unchanged:headers,public_accessors_unchanged:accessors,inverse,total_source_bytes:modules.reduce((n,x)=>n+x.source_pin.bytes,0),status:"SOURCE_ONLY_ALL45_REQUIRE_NATIVE_VERIFICATION",new_mathematical_endpoints:0};
  }
  function verifyOutputs(sources,originalText,specText,evidence){const {original,spec}=validateInputs(originalText,specText,evidence);return inverseSources(sources,spec,original);}
  return{generate,verifyOutputs,validateInputs};
}
if(typeof module!=="undefined"&&module.exports)module.exports=Data5PartitionV1;
Data5PartitionV1;
