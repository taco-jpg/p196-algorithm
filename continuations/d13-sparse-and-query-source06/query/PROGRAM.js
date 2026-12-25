function sha256Utf8(str) {
 const bytes=[];
 for(const ch of str){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}
 const bits=bytes.length*8;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let s=24;s>=0;s-=8)bytes.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)bytes.push((lo>>>s)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<bytes.length;p+=64){
  const w=new Uint32Array(64);for(let i=0;i<16;i++)w[i]=(bytes[p+4*i]<<24)|(bytes[p+4*i+1]<<16)|(bytes[p+4*i+2]<<8)|bytes[p+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(r(a,7)^r(a,18)^(a>>>3))+w[i-7]+(r(b,17)^r(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const s1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
  const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return H.map(n=>n.toString(16).padStart(8,"0")).join("");
}
function fourSixEighteenMonitorCore() {
  "use strict";
  const WORD=Object.freeze([4,6,14,9,0,0,0,7,15,5,11,4,8,16,14,10,2,2]);
  const FIXED_LOW=Object.freeze({offset:6,value:0});
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  function predicate(j,x){
    need(nat(j)&&j<18&&validToken(x),"eighteen-row predicate domain");
    return x.v===WORD[j]&&(j!==0||x.p%2===0)&&(j!==FIXED_LOW.offset||x.l===FIXED_LOW.value);
  }
  function decode(q,k){
    need(nat(q)&&q<19&&nat(k),"eighteen-row decoder domain");
    return k>0&&k<18&&((q<18&&k===q)||(q===18&&(k===1||k===12)));
  }
  function step(q,x){
    need(nat(q)&&q<19&&validToken(x),"eighteen-row transition domain");
    const hit=q===17&&predicate(17,x)?1:0;
    let next=0;
    if(predicate(0,x))next=q===11?18:1;
    else if(q===18){
      if(predicate(1,x))next=2;
      else if(predicate(12,x))next=13;
    }else if(q>0&&q<17&&predicate(q,x))next=q+1;
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===18&&tokens.every(validToken),"direct eighteen-row domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<19,"eighteen-row scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,overlapIdentities=0;
    for(let q=0;q<19;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=18,"all outputs are live");
      for(let k=0;k<=18;k++){
        const logical=k>0&&k<18&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact all-prefix decoder step including overlap");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,17)&&predicate(17,x)),"exact eighteen-row rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=18;k++){
      need(!decode(0,k),"empty reset");
      need(decode(18,k)===(k===1||k===12),"exact two-prefix overlap state");
      overlapIdentities++;
    }
    return{transitions,decoderIdentities,rejectionIdentities,overlapIdentities,emptyReset:true,allPrefixIdentity:true};
  }
  return Object.freeze({WORD,FIXED_LOW,predicate,decode,step,direct,scan,checkEncoding});
}

function savedSeventeenthFourSixEighteenModule(){
"use strict";
// Definition only. The root-owned durable guard must be consumed before one invocation.
const PARENT={"blob":"2f4cc704c7c9cc81e29abc9b5843a05d8aaf7c63","sha256":"7c0cef96e4e99f37129e5cea39028bc174af3f96b2ba932a27a9ef511cb346aa","bytes":619729,"nodes":2946,"edges":5491};
const INPUTS=[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699],["9aa2d749216a53908b3b2e452b7b8ebae33adde0","203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6",532624]];
const CURRENT={"blob":"516770f523e3cbcaf18b43a600824b3c0092077f","sha256":"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8","bytes":1356314,"nodes":2946,"edges":4724};
const PARENT12={"blob":"34e51feeb460308d24487d4054d88c1c344cd030","sha256":"37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63","bytes":930382,"nodes":2957,"edges":4743};
const PARENT13={"blob":"6ed4540cea8d64ebe398c75e007e1032e61d12d4","sha256":"f895079f7b14c7ce1b6798269b7e464c7a95374bf86b88a72dad7fbe225b3a42","bytes":1006843,"nodes":2961,"edges":4753};
const PARENT14={"blob":"c06d261b044ca8065669f2c8d7f2b95441fc44b5","sha256":"9ed8dd1df013dd0fcfb5a927920c3167ed4f655d83f87fc2d3f1b294dcdba36e","bytes":1092197,"nodes":2965,"edges":4763};
const PARENT15={"blob":"ba5f3e26585a5853309dc5f4c00c0c1ec722c271","sha256":"d7563e73c81d9f90ef19b89461023627690159992a85edbe04f4b41ae042b044","bytes":1181451,"nodes":2969,"edges":4773};
const PARENT16={"blob":"af5f082c483f724be2320147691c381de2ed40a8","sha256":"430636be0facb5d3246256cf2ba6562a803a7af9c1aa7695add52ba766fa84f9","bytes":1269298,"nodes":2975,"edges":4788};
const PARENT17={"blob":"b13de3467e3a507a303bcdc4a4b12a9b4bc9c63f","sha256":"08529c874ef5b529915662933026b7cfa3c3449fb3a5ffe85be42df2823f7437","bytes":1357136,"nodes":2981,"edges":4803};
const SOURCES=[{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules","source_blob":"5ed8f7dc2d499e4abb5a1820c034a2f21c4cd7f8","source_sha256":"6806c22172281c9aaeef529e679ee937650594d8434f79c1e30aa4869c2a9708","source_bytes":3085,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenTurn.highs_forced"]},{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets","source_blob":"09f1a0771186eb499167e4091d2b0bdf5d9e7486","source_sha256":"db7abc92f4a2938fa0a055341e28f33877e1fe4794f6441e56f04d6ab4de660a","source_bytes":59719,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_twelve_inlets","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_thirteen_inlets","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.four_sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_four_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.low_six_forces_low_ten","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.three_sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_three_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_low_six","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_sixth_one"]},{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenPhysical","source_blob":"54d4a388498f37bba6bae6fd0739d7c4528aca6c","source_sha256":"8c6b7b1dc6d1ad9f06e6eeb60d8fbbcd486c5d267ecc90cda49ef0beeaafdd46","source_bytes":4296,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenTurn.rules_of_twelve_windows","UniformSixRelaxationProbe.EvenFourSixEighteenTurn.fields_rules","UniformSixRelaxationProbe.EvenFourSixEighteenTurn.fields_normalized_rules"]},{"module":"P196.UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor","source_blob":"c55cc6c207fe9c2e7055fae2743e162f53f818ec","source_sha256":"bfcee0ec5d89a41933f190b59063ffda00d215200a218f721c903412c764929d","source_bytes":9481,"endpoints":["UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.decode_reset","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.decode_step","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.monitorOK_iff","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.delta_live","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.overlap_decode","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.scan_decode_active","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.digit_pack","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.pack_digit","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_reset_zero","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_decode_reset","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_decode_step","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_monitorOK_iff","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_scan_noWord_admissible","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_path_excludes_word"]},{"module":"P196.UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor","source_blob":"e7a4f7f4634011c02df97ae632ebb8e914251637","source_sha256":"31cc19d75f924f3a4780b641bd435821969ae6679e10f1933834fee3a1e1c831","source_bytes":8164,"endpoints":["UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_no_normalized_eighteen_row_word","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_normalized_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.first228_normalized_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_no_eighteen_row_word","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.first228_packed_monitorOK"]},{"module":"P196.UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor","source_blob":"a2dd8ffe8cac5e43bbd48e3e45b15d5ea68fb86f","source_sha256":"91157b8d517bf74262c7fe957eccc0ec67511e5eacaa73bb425b73ef28b061dd","source_bytes":8204,"endpoints":["UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_family_predicate","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_decode_step","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_monitorOK_iff","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_path_excludes_word","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.fields_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.first228_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.fields_normalized_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.first228_normalized_code_packed_monitorOK"]},{"module":"P196.UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle","source_blob":"6d63177ac57d07e9a13537538a331189586803d7","source_sha256":"8d0458c1f3a6f0a90e1d72c2a1779d208f50ca2defb4bbee2bbf23ea313396b6","source_bytes":42202,"endpoints":["UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_sixteen_fourteen_twelve","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_twelve_low_one","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_eight_eight_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.literal_certificate","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_certificate","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_recorded_inlets","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_row_bindings","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_monitor_steps","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.cycle_periodic","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.recurrent_nonreference","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.recurrent_relaxation_witness"]}];
const LIMIT=Object.freeze({nodes:23848,edges:38424,transitions:38424,overall_ms:55000,result_bytes:16777216});
const COL=["w","z","x"],U=[2,4,8,16,14,10],B=2946,N=2957,N13=2961,N14=2965,N15=2969,N16=2975,N17=2981,RADIX=14,CODES=2744,NEW_RADIX=19,NEW_CODES=6859;
const need=(b,m)=>{if(!b)throw Error(m);};
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const bytes=s=>unescape(encodeURIComponent(s)).length;
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let consumed=false;

function mapSixthInputs(rawBase,rawSix,rawParent){
const raw=[rawBase,rawSix,rawParent];raw.forEach((s,i)=>need(typeof s==="string"&&bytes(s)===INPUTS[i][2]&&sha256Utf8(s)===INPUTS[i][1],"immutable input "+i));
const [input,six,parent]=raw.map(JSON.parse),g=parent.graph,rows=input.rows,five=six.graph.five_row_nodes;
need(input.schema==="p196-saved-scc-history-input-v1"&&input.node_count===159&&input.edge_count===421&&same(input.clock,U),"base identity");
need(six.schema==="p196-saved-six-row-support-lift-v1"&&six.lifted_five_row_states===2911&&six.remaining_six_row_arrows===5453,"saved six identity");
need(parent.schema==="p196-saved-fifth-gap-interval-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.mode==="binary_last"&&parent.product_nodes===2929&&parent.remaining_product_transitions===5463,"sixth identity");
need(same(g.node_fields,["fifth_parent_id","new_interval_prefix_code"])&&same(g.parent_node_fields,["parent_id","twelve_prefix_code"])&&same(g.middle_node_fields,["parent_product_id","new_prefix_code"])&&same(g.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"payload schemas");
need(g.nodes.length===2929&&g.adjacency.length===2929&&g.parent_node_payloads.length===2921&&g.middle_node_payloads.length===2915&&g.ancestor_node_payloads.length===2913&&rows.length===159&&five.length===2911,"payload sizes");
const lows=rows.map(r=>{need(nat(r.p)&&r.p<6&&COL.every(c=>nat(r[c])&&r[c]<=18)&&(r.b===0||r.b===1),"row bounds");const z=Math.floor((r.w+r.b)/10),x=Math.floor((r.z+z)/10);need(z<=1&&x<=1,"derived ports");return [r.b,z,x];});
const base=g.nodes.map(n=>{const f=g.parent_node_payloads[n[0]],m=g.middle_node_payloads[f[0]],a=g.ancestor_node_payloads[m[0]],b=five[a[0]];need(b&&b.path.length===5,"inherited history");return b;});
let edges=0;for(let u=0;u<2929;u++){const a=g.adjacency[u];need(new Set(a).size===a.length,"saved edge uniqueness");edges+=a.length;for(const v of a){need(nat(v)&&v<2929,"saved target");for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"saved overlap");need(rows[base[v].path[4]].p===(rows[base[u].path[4]].p+1)%6,"clock edge");}}
need(edges===5463,"saved edge total");return {input,six,parent,g,rows,lows,base};
}



function mapSeventhInputs(rawBase,rawSix,rawSixth,rawParent){
 const prior=mapSixthInputs(rawBase,rawSix,rawSixth),s=INPUTS[3];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"seventh immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-sixth-triple-zero-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2933&&parent.remaining_product_transitions===5472,"seventh identity");
 need(same(g.node_fields,["sixth_parent_id","triple_zero_prefix_code"])&&same(g.parent_graph,prior.g),"exact sixth parent payload");
 need(g.nodes.length===2933&&g.adjacency.length===2933,"seventh payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2929&&nat(n[1])&&n[1]<2097152,"seventh state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2933;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"seventh unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2933,"seventh target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"seventh retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"seventh five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"seventh clock");
  }
 }
 need(edges===5472,"seventh edge total");
 return{input:prior.input,six:prior.six,sixth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}
function mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawParent){
 const prior=mapSeventhInputs(rawBase,rawSix,rawSixth,rawSeventh),s=INPUTS[4];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"eighth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-seventh-eleven-ninth-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5489,"eighth identity");
 need(same(g.node_fields,["seventh_parent_id","ninth_prefix_code"])&&same(g.parent_graph,prior.g),"exact seventh parent payload");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"eighth payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2933&&nat(n[1])&&n[1]<68719476736,"eighth state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2943;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"eighth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2943,"eighth target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"eighth retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"eighth five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"eighth clock");
  }
 }
 need(edges===5489,"eighth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}

function mapNinthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth,rawParent){
 const prior=mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth),s=INPUTS[5];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"ninth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-eighth-eleven-sixteen-filter-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5486,"ninth identity");
 need(same(g.node_fields,["eighth_parent_id"])&&same(g.parent_graph,prior.g)&&g.all_parent_ids_preserved===true&&g.identity_parent_embedding===true,"exact identity eighth parent");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"ninth payload size");
 const base=g.nodes.map((n,i)=>{need(n.length===1&&n[0]===i,"identity ninth coordinates");return prior.base[i];});
 let edges=0;
 for(let u=0;u<2943;u++){
  need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"ninth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<2943&&prior.g.adjacency[u].includes(v),"exact ninth retained edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"ninth five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"ninth clock");
  }
 }
 need(edges===5486,"ninth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.seventh,eighth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}


function mapTenthInputs(raws) {
 need(PARENT!==null&&typeof PARENT==="object","future parent is UNBOUND");
 need(/^[0-9a-f]{40}$/.test(PARENT.blob)&&/^[0-9a-f]{64}$/.test(PARENT.sha256)&&nat(PARENT.bytes)&&PARENT.bytes>0,"exact future parent identity");
 need(nat(PARENT.nodes)&&PARENT.nodes>0&&PARENT.nodes<=LIMIT.nodes&&nat(PARENT.edges)&&PARENT.edges<=LIMIT.edges,"future parent counts");
 need(Array.isArray(raws)&&raws.length===7,"six ancestors and exact tenth result");
 const prior=mapNinthInputs(...raws.slice(0,6)),raw=raws[6];
 need(typeof raw==="string"&&bytes(raw)===PARENT.bytes&&sha256Utf8(raw)===PARENT.sha256,"exact tenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-ninth-eleven-sixteen-high-tail-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed tenth schema");
 need(parent.product_nodes===PARENT.nodes&&parent.remaining_product_transitions===PARENT.edges,"bound tenth counts");
 need(same(g.node_fields,["ninth_parent_id","high_tail_prefix_code"])&&same(g.parent_graph,prior.g),"exact entire ninth parent context");
 need(g.nodes.length===PARENT.nodes&&g.adjacency.length===PARENT.nodes,"tenth payload size");
 const base=g.nodes.map(n=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<2943&&nat(n[1])&&n[1]<2097152,"tenth ID and old monitor");
  return prior.base[n[0]];
 });
 let total=0;
 for(let u=0;u<PARENT.nodes;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"tenth unique stored arrows");
  total+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<PARENT.nodes&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"tenth exact retained parent arrow");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"tenth five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"tenth clock seam");
  }
 }
 need(total===PARENT.edges,"exact saved tenth edge total");
 // Actual outgoing high ports are propagated right-to-left from the
 // fixed uniform-right boundary. They are not independent carry choices.
 const highs=prior.rows.map(r=>{
  const hx=Math.floor((r.x+Math.floor(U[r.p]/10))/10);
  const hz=Math.floor((r.z+hx)/10),hw=Math.floor((r.w+hz)/10);
  need([hw,hz,hx].every(h=>h===0||h===1),"binary derived high ports");
  return[hw,hz,hx];
 });
 return{...prior,ninth:prior.parent,parent,g,base,highs};
}

function mapEleventhInputs(raws){
 need(Array.isArray(raws)&&raws.length===8,"six ancestors, tenth, exact eleventh parent");
 const prior=mapTenthInputs(raws.slice(0,7)),raw=raws[7];
 need(typeof raw==="string"&&bytes(raw)===CURRENT.bytes&&sha256Utf8(raw)===CURRENT.sha256,"exact eleventh raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-tenth-linked-six-filter-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed eleventh schema");
 need(parent.product_nodes===B&&parent.remaining_product_transitions===CURRENT.edges,"exact eleventh counts");
 need(same(g.node_fields,["tenth_parent_id"])&&same(g.parent_graph,prior.g)&&g.all_parent_ids_preserved===true&&g.identity_parent_embedding===true,"entire exact tenth graph and identity IDs");
 need(g.nodes.length===B&&g.adjacency.length===B,"eleventh payload size");
 const base=g.nodes.map((n,i)=>{need(Array.isArray(n)&&n.length===1&&n[0]===i,"all original parent IDs");return prior.base[i];});
 let edges=0;
 for(let u=0;u<B;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"eleventh unique stored arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<B&&prior.g.adjacency[u].includes(v),"eleventh exact retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"eleventh same five-row history");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"eleventh phase seam");
  }
 }
 need(edges===CURRENT.edges,"exact 4724 retained parent arrows");
 need(parent.linked_case_count===1776&&parent.linked_cases.length===1776,"saved linked case identity");
 need(parent.rejected_transitions===767&&g.edge_decisions.length===PARENT.edges,"saved complete old partition");
 need(same(g.edge_decision_fields,["source_id","target_id","column_mask","even_w_case_id","even_z_case_id","even_x_case_id"]),"saved linked edge decision schema");
 const edgeRecords=new Map();
 for(const e of g.edge_decisions){
  need(Array.isArray(e)&&(e.length===3||e.length===6),"old edge record shape");
  const[u,v,mask]=e,key=u+","+v;
  need(nat(u)&&u<B&&nat(v)&&v<B&&nat(mask)&&mask<8&&prior.g.adjacency[u].includes(v)&&!edgeRecords.has(key),"unique original linked edge");
  need(g.adjacency[u].includes(v)===(mask===0),"original accepted linked partition unchanged");
  const even=prior.rows[base[u].path[0]].p%2===0;
  need(e.length===(even?6:3),"old even-window case suffix");
  if(even)for(let c=0;c<3;c++){
   const id=e[3+c];need(nat(id)&&id<parent.linked_cases.length&&parent.linked_cases[id].id===id,"old case ID");
  }
  edgeRecords.set(key,e);
 }
 return{...prior,tenth:prior.parent,parent,g,base,edgeRecords};
}
function mapTwelfthInputs(raws){
 need(Array.isArray(raws)&&raws.length===9,"six ancestors, tenth, eleventh, exact twelfth parent");
 const prior=mapEleventhInputs(raws.slice(0,8)),raw=raws[8];
 need(typeof raw==="string"&&bytes(raw)===PARENT12.bytes&&sha256Utf8(raw)===PARENT12.sha256,"exact twelfth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-eleventh-two-eight-words-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed twelfth schema");
 need(parent.product_nodes===N&&parent.remaining_product_transitions===PARENT12.edges,"exact twelfth counts");
 need(same(g.node_fields,["eleventh_parent_id","eight_word_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact eleventh graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old canonical parent preservation");
 need(g.nodes.length===N&&g.adjacency.length===N,"twelfth payload size");
 need(g.seed_product_ids_in_parent_order.length===B&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"old canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<B&&nat(n[1])&&n[1]<CODES,"saved old monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved twelfth contexts");keys.add(key);
  if(i<B)need(n[0]===i,"old original parent ID preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"twelfth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"twelfth exact retained eleventh edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"twelfth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"twelfth phase seam");
  }
 }
 need(edges===PARENT12.edges,"exact 4743 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged old linked case provenance");
 return{...prior,eleventh:prior.parent,parent,g,base};
}
function mapThirteenthInputs(raws){
 need(Array.isArray(raws)&&raws.length===10,"nine inherited inputs and exact thirteenth parent");
 const prior=mapTwelfthInputs(raws.slice(0,9)),raw=raws[9];
 need(typeof raw==="string"&&bytes(raw)===PARENT13.bytes&&sha256Utf8(raw)===PARENT13.sha256,"exact thirteenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-twelfth-ten-row-gap-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed thirteenth schema");
 need(parent.product_nodes===N13&&parent.remaining_product_transitions===PARENT13.edges,"exact thirteenth counts");
 need(same(g.node_fields,["twelfth_parent_id","ten_row_gap_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact twelfth graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old thirteenth canonical parent preservation");
 need(g.nodes.length===N13&&g.adjacency.length===N13,"thirteenth payload size");
 need(g.seed_product_ids_in_parent_order.length===N&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"original thirteenth canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<N&&nat(n[1])&&n[1]<CODES,"saved ten-row monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved thirteenth contexts");keys.add(key);
  if(i<N)need(n[0]===i,"all old twelfth parent IDs preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N13;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"thirteenth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N13&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"thirteenth exact retained twelfth edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"thirteenth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"thirteenth phase seam");
  }
 }
 need(edges===PARENT13.edges,"exact4753 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged linked provenance through thirteenth parent");
 return{...prior,twelfth:prior.parent,parent,g,base};
}
function mapFourteenthInputs(raws){
 need(Array.isArray(raws)&&raws.length===11,"ten inherited inputs and exact fourteenth parent");
 const prior=mapThirteenthInputs(raws.slice(0,10)),raw=raws[10];
 need(typeof raw==="string"&&bytes(raw)===PARENT14.bytes&&sha256Utf8(raw)===PARENT14.sha256,"exact fourteenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-thirteenth-seventeen-ten-row-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed fourteenth schema");
 need(parent.product_nodes===N14&&parent.remaining_product_transitions===PARENT14.edges,"exact fourteenth counts");
 need(same(g.node_fields,["thirteenth_parent_id","seventeen_ten_row_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact thirteenth graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old fourteenth canonical parent preservation");
 need(g.nodes.length===N14&&g.adjacency.length===N14,"fourteenth payload size");
 need(g.seed_product_ids_in_parent_order.length===N13&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"original fourteenth canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<N13&&nat(n[1])&&n[1]<CODES,"saved seventeen monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved fourteenth contexts");keys.add(key);
  if(i<N13)need(n[0]===i,"all old thirteenth parent IDs preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N14;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"fourteenth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N14&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"fourteenth exact retained thirteenth edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"fourteenth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"fourteenth phase seam");
  }
 }
 need(edges===PARENT14.edges,"exact4763 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged linked provenance through fourteenth parent");
 return{...prior,thirteenth:prior.parent,parent,g,base};
}
function mapFifteenthInputs(raws){
 need(Array.isArray(raws)&&raws.length===12,"eleven inherited inputs and exact fifteenth parent");
 const prior=mapFourteenthInputs(raws.slice(0,11)),raw=raws[11];
 need(typeof raw==="string"&&bytes(raw)===PARENT15.bytes&&sha256Utf8(raw)===PARENT15.sha256,"exact fifteenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-fourteenth-eight-eight-ten-row-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed fifteenth schema");
 need(parent.product_nodes===N15&&parent.remaining_product_transitions===PARENT15.edges,"exact fifteenth counts");
 need(same(g.node_fields,["fourteenth_parent_id","eight_eight_ten_row_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact fourteenth graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old fifteenth canonical parent preservation");
 need(g.nodes.length===N15&&g.adjacency.length===N15,"fifteenth payload size");
 need(g.seed_product_ids_in_parent_order.length===N14&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"original fifteenth canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<N14&&nat(n[1])&&n[1]<CODES,"saved eight-eight monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved fifteenth contexts");keys.add(key);
  if(i<N14)need(n[0]===i,"all old fourteenth parent IDs preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N15;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"fifteenth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N15&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"fifteenth exact retained fourteenth edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"fifteenth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"fifteenth phase seam");
  }
 }
 need(edges===PARENT15.edges,"exact4773 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged linked provenance through fifteenth parent");
 return{...prior,fourteenth:prior.parent,parent,g,base};
}
function mapSixteenthInputs(raws){
 need(Array.isArray(raws)&&raws.length===13,"twelve inherited inputs and exact sixteenth parent");
 const prior=mapFifteenthInputs(raws.slice(0,12)),raw=raws[12];
 need(typeof raw==="string"&&bytes(raw)===PARENT16.bytes&&sha256Utf8(raw)===PARENT16.sha256,"exact sixteenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-fifteenth-seventeen-twelve-low-one-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed sixteenth schema");
 need(parent.product_nodes===N16&&parent.remaining_product_transitions===PARENT16.edges,"exact sixteenth counts");
 need(same(g.node_fields,["fifteenth_parent_id","seventeen_twelve_low_one_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact fifteenth graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old sixteenth canonical parent preservation");
 need(g.nodes.length===N16&&g.adjacency.length===N16,"sixteenth payload size");
 need(g.seed_product_ids_in_parent_order.length===N15&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"original sixteenth canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<N15&&nat(n[1])&&n[1]<CODES,"saved twelve-low-one monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved sixteenth contexts");keys.add(key);
  if(i<N15)need(n[0]===i,"all old fifteenth parent IDs preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N16;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"sixteenth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N16&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"sixteenth exact retained fifteenth edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"sixteenth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"sixteenth phase seam");
  }
 }
 need(edges===PARENT16.edges,"exact4788 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged linked provenance through sixteenth parent");
 return{...prior,fifteenth:prior.parent,parent,g,base};
}
function mapSeventeenthInputs(raws){
 need(Array.isArray(raws)&&raws.length===14,"thirteen inherited inputs and exact seventeenth parent");
 const prior=mapSixteenthInputs(raws.slice(0,13)),raw=raws[13];
 need(typeof raw==="string"&&bytes(raw)===PARENT17.bytes&&sha256Utf8(raw)===PARENT17.sha256,"exact seventeenth raw bytes");
 const parent=JSON.parse(raw),g=parent.graph;
 need(parent.schema==="p196-saved-sixteenth-seventeen-sixteen-fourteen-twelve-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed seventeenth schema");
 need(parent.product_nodes===N17&&parent.remaining_product_transitions===PARENT17.edges,"exact seventeenth counts");
 need(same(g.node_fields,["sixteenth_parent_id","seventeen_sixteen_fourteen_twelve_prefix_code"])&&same(g.parent_graph,prior.g),"entire exact sixteenth graph");
 need(g.all_parent_ids_preserved===true&&g.original_numeric_ids_are_canonical_seed_ids===true,"old seventeenth canonical parent preservation");
 need(g.nodes.length===N17&&g.adjacency.length===N17,"seventeenth payload size");
 need(g.seed_product_ids_in_parent_order.length===N16&&g.seed_product_ids_in_parent_order.every((x,i)=>x===i),"original seventeenth canonical seed IDs");
 const keys=new Set();
 const base=g.nodes.map((n,i)=>{
  need(Array.isArray(n)&&n.length===2&&nat(n[0])&&n[0]<N16&&nat(n[1])&&n[1]<CODES,"saved twelve-row monitor and parent domain");
  const key=n[0]*CODES+n[1];need(!keys.has(key),"distinct saved seventeenth contexts");keys.add(key);
  if(i<N16)need(n[0]===i,"all old sixteenth parent IDs preserved");
  return prior.base[n[0]];
 });
 let edges=0;
 for(let u=0;u<N17;u++){
  need(Array.isArray(g.adjacency[u])&&new Set(g.adjacency[u]).size===g.adjacency[u].length,"seventeenth unique saved arrows");
  edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<N17&&prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"seventeenth exact retained sixteenth edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"seventeenth exact five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"seventeenth phase seam");
  }
 }
 need(edges===PARENT17.edges,"exact4803 retained parent arrows");
 need(parent.inherited_linked_cases.case_count===1776&&same(parent.inherited_linked_cases.source,CURRENT),"unchanged linked provenance through seventeenth parent");
 return{...prior,sixteenth:prior.parent,parent,g,base};
}
function accept(bundle){
 need(bundle&&bundle.status==="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"&&Array.isArray(bundle.entries)&&bundle.entries.length===SOURCES.length,"actual seven-source acceptance required");
 const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x),hex64=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 for(let i=0;i<SOURCES.length;i++){
  const a=bundle.entries[i],s=SOURCES[i];
  need(a.module===s.module&&a.source_blob===s.source_blob&&a.source_sha256===s.source_sha256&&a.source_bytes===s.source_bytes&&a.audited_endpoints===s.endpoints.length,"exact accepted source and audit count");
  need(a.status==="passed"&&a.strict_exit===0&&a.replay_exit===0&&a.audit_exit===0&&a.same_object===true,"three actual same-object stages");
  need(a.original_master_status==="passed"||a.original_master_status==="failed","original whole-master status preserved");
  need(hex64(a.object_sha256)&&nat(a.object_bytes)&&a.object_bytes>0&&hex40(a.source_commit)&&hex40(a.receipt_commit)&&nat(a.run_id)&&a.run_id>0,"actual immutable run/object binding");
  need(hex40(a.master_blob)&&hex64(a.master_sha256)&&hex40(a.target_blob)&&hex64(a.target_receipt_sha256),"actual original raw master and target identity");
  need(a.full_intake&&hex40(a.full_intake.blob)&&hex64(a.full_intake.sha256)&&nat(a.full_intake.bytes)&&a.full_intake.bytes>0,"reviewed complete raw evidence intake");
  need(a.axioms&&same(Object.keys(a.axioms).sort(),s.endpoints.slice().sort()),"exact imported endpoint names");
  for(const name of s.endpoints)need(Array.isArray(a.axioms[name])&&a.axioms[name].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"permitted actual imported axiom map");
  need(a.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&a.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","accepted pinned runtime");
 }
 return bundle;
}


function syntheticControls(mon){
 const encoding=mon.checkEncoding();let completeWords=0,coefficientMismatches=0,inletMismatches=0,freeInletControls=0,properPrefixes=0,rotatedWords=0;
 const tokens=(terminal,phase)=>mon.WORD.map((v,j)=>({v,l:j===17?terminal:0,p:(phase+j)%6}));
 for(let terminal=0;terminal<2;terminal++)for(let phase=0;phase<6;phase++){
  const xs=tokens(terminal,phase),expected=phase%2===0?1:0,got=mon.scan(xs);
  need(mon.direct(xs)===expected&&got.hit===expected&&got.hit_at===(expected?17:-1),"both terminal inlets and six initial phases");
  completeWords++;
  for(let at=0;at<17;at++){
   const changed=xs.map((x,j)=>({...x,l:j===at?1-x.l:x.l}));
   const expectedFlip=at===mon.FIXED_LOW.offset?0:expected;
   need(mon.scan(changed).hit===expectedFlip&&mon.direct(changed)===expectedFlip,"one fixed inlet and every other source inlet free");
   if(at===mon.FIXED_LOW.offset)inletMismatches++;else freeInletControls++;
  }
  for(let at=0;at<18;at++)for(let value=0;value<19;value++)if(value!==xs[at].v){
   const changed=xs.map((x,j)=>({...x,v:j===at?value:x.v}));
   need(mon.scan(changed).hit===0&&mon.direct(changed)===0,"every single coefficient mismatch retained");
   coefficientMismatches++;
  }
 }
 const xs=tokens(0,0);
 for(let len=0;len<18;len++){need(mon.scan(xs.slice(0,len)).hit===0,"no proper-prefix rejection");properPrefixes++;}
 for(let rotation=0;rotation<18;rotation++){
  const ring=Array.from({length:36},(_,j)=>({...xs[(rotation+j)%18],p:(rotation+j)%6}));
  let directAt=-1;
  for(let end=17;end<ring.length;end++)if(mon.direct(ring.slice(end-17,end+1))){directAt=end;break;}
  const scanned=mon.scan(ring);need(scanned.hit_at===directAt&&scanned.hit===1&&directAt>=0,"all cyclic eighteen-row seams");rotatedWords++;
 }
 need(same(mon.WORD.flatMap((x,j)=>x===4?[j]:[]),[0,11]),"two initial-value positions");
 need(same(mon.step(11,{v:4,l:0,p:0}),{next:18,hit:0}),"eligible repeated four keeps lengths1 and12");
 need(same(mon.step(18,{v:6,l:1,p:1}),{next:2,hit:0}),"overlap short branch survives on six");
 need(same(mon.step(18,{v:8,l:0,p:0}),{next:13,hit:0}),"overlap long branch survives on eight");
 need(same(mon.step(11,{v:4,l:0,p:1}),{next:12,hit:0}),"odd repeated four extends only the long prefix");
 need(same(mon.step(1,{v:4,l:0,p:0}),{next:1,hit:0}),"new eligible head restarts a short prefix");
 need(same(mon.step(1,{v:4,l:0,p:1}),{next:0,hit:0}),"odd head neither starts nor extends a short prefix");
 const tails=Array.from({length:12},(_,j)=>j+6).map(k=>mon.WORD.slice(k-5,k).join(","));
 need(new Set(tails).size===12,"twelve distinct long-prefix five-row suffixes");
 return{encoding,completeWords,coefficientMismatches,inletMismatches,freeInletControls,properPrefixes,rotatedWords,
  parity_only_at_offset0:true,fixed_low_offsets:[6],all_other_source_lows_free:true,target17_inlet_free:true,
  all_prefixes_preserved:true,overlap_state18_lengths:[1,12],distinct_long_suffixes:tails,
  control_scope:"All local transitions/decoder/hit identities are exhaustive. Whole-word controls cover every single coefficient mismatch, the fixed offset6 inlet flip, every individual free-inlet flip, both terminal inlets, all phases and rotations. Arbitrary-word completeness relies on the accepted generic prefix semantics and exact local decoder identity, not exhaustive enumeration of 2^18 low assignments."};
}
function refine(raws,bundle){
 need(!consumed,"query18 already consumed");consumed=true;
 const started=Date.now();let stage="input_and_acceptance",evaluations=0;
 try{
 const accepted=accept(bundle),ctx=mapSeventeenthInputs(raws),{input,parent,g,rows,lows,highs,base,edgeRecords,eleventh}=ctx;
 const deadline=()=>need(Date.now()-started<=LIMIT.overall_ms,"fixed query18 deadline");
 const mon=fourSixEighteenMonitorCore(),controls=syntheticControls(mon);
 const token=(d,c)=>({v:rows[d][COL[c]],l:lows[d][c],p:rows[d].p});
 const wordMask=ds=>{
  need(ds.length===18,"exact eighteen-row word");let mask=0;
  for(let c=0;c<3;c++)if(mon.direct(ds.map(d=>token(d,c))))mask|=1<<c;
  return mask;
 };
 const unpack=code=>[code%NEW_RADIX,Math.floor(code/NEW_RADIX)%NEW_RADIX,Math.floor(code/(NEW_RADIX*NEW_RADIX))];
 const pack=q=>q[0]+NEW_RADIX*q[1]+NEW_RADIX*NEW_RADIX*q[2];
 stage="five_row_compatibility";
 const compatible=base.map(f=>COL.map((_,c)=>{
  const found=new Set();
  for(let initial=0;initial<19;initial++){
   const scanned=mon.scan(f.path.map(d=>token(d,c)),initial);
   if(!scanned.hit)found.add(scanned.state);
  }
  need(found.size>=1&&found.size<=2,"two compatible states per five-row column suffix");
  need(Array.from(found).every(q=>q>=0&&q<=18),"only live states after a nonempty history");
  const long=new Set(Array.from(found).flatMap(q=>Array.from({length:12},(_,j)=>j+6).filter(k=>mon.decode(q,k))));
  need(long.size<=1,"one long prefix from twelve distinct suffixes, including state18");
  const reset=mon.scan(f.path.map(d=>token(d,c)),0);
  need(!reset.hit&&reset.state<=5&&found.has(reset.state),"canonical empty-reset suffix is compatible");
  return found;
 }));
 deadline();
 const nodes=[],adj=[],cuts=[],index=new Map(),seed=[],discovery=[],depth=[],copies=Array(N17).fill(0);
 function intern(p,code,from){
  need(nat(p)&&p<N17&&nat(code)&&code<NEW_CODES,"product coordinates");
  const key=p*NEW_CODES+code;need(Number.isSafeInteger(key),"lossless product key");
  if(index.has(key))return index.get(key);
  const qs=unpack(code),last=rows[base[p].path[4]];
  for(let c=0;c<3;c++){
   need(compatible[p][c].has(qs[c]),"same saved five-row suffix compatibility");
   for(let k=1;k<18;k++)if(mon.decode(qs[c],k))need(last.p%2===(k-1)%2,"every active prefix has its actual even start");
  }
  need(nodes.length<LIMIT.nodes&&++copies[p]<=8,"eight-copy node bound");
  const id=nodes.length;index.set(key,id);nodes.push([p,code]);adj.push([]);
  discovery.push(from);depth.push(from<0?0:depth[from]+1);return id;
 }
 stage="one_new_product";
 for(let p=0;p<N17;p++){
  const qs=COL.map((_,c)=>{const s=mon.scan(base[p].path.map(d=>token(d,c)),0);need(!s.hit,"five rows cannot complete eighteen");return s.state;});
  const id=intern(p,pack(qs),-1);need(id===p,"canonical seed retains original numeric parent ID");seed.push(id);
 }
 function context17(id){
  const extra=[];let at=id;
  for(let k=0;k<12&&discovery[at]>=0;k++){extra.push(base[nodes[at][0]].path[4]);at=discovery[at];}
  return base[nodes[at][0]].path.concat(extra.reverse());
 }
 let directChecks=0;
 for(let u=0;u<nodes.length;u++){
  if((u&127)===0)deadline();
  const[p,code]=nodes[u],qs=unpack(code);
  for(const v of g.adjacency[p]){
   need(++evaluations<=LIMIT.transitions,"eight-copy candidate-arrow bound");
   const d=base[v].path[4],out=qs.map((q,c)=>mon.step(q,token(d,c)));
   let mask=0;for(let c=0;c<3;c++)if(out[c].hit)mask|=1<<c;
   const history=context17(u);
   if(history.length===17){need(wordMask(history.concat([d]))===mask,"encoded hit equals actual discovery word");directChecks++;}
   if(mask){need(history.length===17,"rejection has a full actual eighteen-row context");cuts.push([u,v,mask,history.concat([d])]);}
   else adj[u].push(intern(v,pack(out.map(s=>s.next)),u));
  }
 }
 const endRow=u=>base[nodes[u][0]].path[4],edgeCount=adj.reduce((n,a)=>n+a.length,0);
 need(evaluations===edgeCount+cuts.length,"complete retained and rejected edge accounting");
 need(edgeCount<=LIMIT.edges,"fixed retained-arrow bound");
 for(let u=0;u<nodes.length;u++)for(const v of adj[u]){
  need(g.adjacency[nodes[u][0]].includes(nodes[v][0]),"every edge retains exact query17 arrow");
  const out=unpack(nodes[u][1]).map((q,c)=>mon.step(q,token(endRow(v),c)));
  need(out.every(s=>!s.hit)&&pack(out.map(s=>s.next))===nodes[v][1],"exact retained monitor transition");
 }
 stage="saved_controls";
 function lineage(p){
  const q16=g.nodes[p][0];
  const q15=g.parent_graph.nodes[q16][0],q14=g.parent_graph.parent_graph.nodes[q15][0],
    q13=g.parent_graph.parent_graph.parent_graph.nodes[q14][0],
    q12=g.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q13][0],
    q11=g.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q12][0],
    q10=g.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q11][0],
    old=g.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q10],
    d=base[p].path[4],x=rows[d];
  return{q16,q15,q14,q13,q12,q11,q10,raw:[p,q16,q15,q14,q13,q12,q11,q10,old[0],d,input.original_ids[d],
    x.p,x.w,x.z,x.x,x.b,lows[d][1],lows[d][2],...highs[d],old[1],
    g.parent_graph.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q12][1],
    g.parent_graph.parent_graph.parent_graph.parent_graph.nodes[q13][1],
    g.parent_graph.parent_graph.parent_graph.nodes[q14][1],g.parent_graph.parent_graph.nodes[q15][1],g.parent_graph.nodes[q16][1],g.nodes[p][1]]};
 }
 const oldCycle=parent.analysis.cycle;
 const expectedFields=["product_id","sixteenth_parent_id","fifteenth_parent_id","fourteenth_parent_id","thirteenth_parent_id","twelfth_parent_id","eleventh_parent_id","tenth_parent_id","ninth_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","high_w","high_z","high_x","high_tail_prefix_code","eight_word_prefix_code","ten_row_gap_prefix_code","seventeen_ten_row_prefix_code","eight_eight_ten_row_prefix_code","seventeen_twelve_low_one_prefix_code","seventeen_sixteen_fourteen_twelve_prefix_code"];
 need(oldCycle&&oldCycle.length===18&&oldCycle.rows.length===18&&same(oldCycle.row_fields,expectedFields),"exact saved query17 cycle schema");
 const oldIds=oldCycle.rows.map(r=>r[0]),oldDense=oldCycle.rows.map(r=>r[9]);
 need(same(oldIds,[2,2929,2931,1957,2435,2568,535,823,1437,2102,2386,2776,55,792,1302,1920,2325,2738]),"exact query17 cycle IDs");
 need(same(oldDense,[127,139,25,45,76,109,125,151,4,44,68,99,123,148,0,41,60,100]),"exact query17 dense rows");
 for(let i=0;i<18;i++){
  const p=oldIds[i],next=oldIds[(i+1)%18],r=oldCycle.rows[i];
  need(same(r,lineage(p).raw),"saved complete parent contexts, exact labels and actual ports");
  need(g.adjacency[p].includes(next),"saved exact closing edge");
  for(let j=0;j<5;j++)need(base[p].path[j]===oldDense[((i-4+j)%18+18)%18],"saved original five-row wraps");
 }
 const oldMasks=oldDense.map((_,i)=>wordMask(Array.from({length:18},(_,j)=>oldDense[(i+j)%18])));
 need(oldMasks[10]===1&&oldMasks.every((m,i)=>i===10||m===0),"only the exact even-start w eighteen-row low-one window is forbidden");
 const oldRotations=[];
 for(let rotation=0;rotation<18;rotation++){
  const p=oldIds[rotation];let qs=unpack(nodes[seed[p]][1]),history=base[p].path.slice(),rejection=null;
  for(let step=1;step<=35;step++){
   const p0=oldIds[(rotation+step-1)%18],p1=oldIds[(rotation+step)%18];
   need(g.adjacency[p0].includes(p1),"rotated actual parent edge");
   const d=base[p1].path[4];history.push(d);const out=qs.map((q,c)=>mon.step(q,token(d,c)));
   let mask=0;for(let c=0;c<3;c++)if(out[c].hit)mask|=1<<c;
   if(mask){need(history.length>=18&&wordMask(history.slice(-18))===mask,"rotated full eighteen-row rejection");rejection={rotation,appended_rows:step,column_mask:mask,dense_word:history.slice(-18)};break;}
   qs=out.map(x=>x.next);
  }
  need(rejection!==null,"all saved-cycle rotations rejected");oldRotations.push(rejection);
 }
 // This control alone may reject an inherited prefix before eighteen observed rows.
 // It asserts absence of an indefinitely admissible old cycle from any state;
 // such early control hits are never used as graph-cut evidence.
 let arbitraryInitialCycleRejections=0,maximumArbitraryInitialHit=0;
 for(let rotation=0;rotation<18;rotation++)for(let initial=0;initial<19;initial++){
  let q=initial,firstHit=-1;
  for(let at=0;at<35;at++){
   const s=mon.step(q,token(oldDense[(rotation+at)%18],0));
   if(s.hit){firstHit=at;break;}q=s.next;
  }
  need(firstHit>=0,"old w cycle rejected from every saved monitor state without seam reset");
  arbitraryInitialCycleRejections++;maximumArbitraryInitialHit=Math.max(maximumArbitraryInitialHit,firstHit);
 }
 const uniformParent=parent.controls.uniform_reference_six_cycle_product_ids;
 need(same(uniformParent,[70,827,1445,2122,2417,2784]),"exact inherited uniform cycle");
 const uniformProduct=uniformParent.map(p=>seed[p]);
 for(let i=0;i<6;i++){
  const p=uniformParent[i],r=rows[base[p].path[4]],q=uniformProduct[i],v=uniformProduct[(i+1)%6];
  need(r.w===U[r.p]&&r.z===U[r.p]&&r.x===U[r.p],"uniform reference labels");
  need(unpack(nodes[q][1]).every(state=>state===0),"uniform monitor remains empty because reference4 occurs only at odd phase");
  need(adj[q].includes(v),"uniform original seam retained");
  need(wordMask(Array.from({length:18},(_,j)=>base[uniformParent[(i+j)%6]].path[4]))===0,"uniform eighteen-row windows retained");
 }
 deadline();stage="one_new_scc";

  const count=nodes.length, reverse=Array.from({length:count},()=>[]);
  for(let u=0;u<count;u++) {
    need(new Set(adj[u]).size===adj[u].length,"product adjacency uniqueness");
    for(const v of adj[u])reverse[v].push(u);
  }
  const visited=new Uint8Array(count), order=[];
  let visits=0;
  for(let root=0;root<count;root++)if(!visited[root]) {
    visited[root]=1;
    const stack=[[root,0]];
    while(stack.length) {
      if((++visits&2047)===0)deadline();
      const top=stack[stack.length-1], u=top[0];
      if(top[1]<adj[u].length) {
        const v=adj[u][top[1]++];
        if(!visited[v]) { visited[v]=1; stack.push([v,0]); }
      } else { order.push(u); stack.pop(); }
    }
  }
  need(order.length===count,"complete product finishing order");
  const component=new Int32Array(count); component.fill(-1);
  const members=[];
  for(let oi=order.length-1;oi>=0;oi--) {
    const root=order[oi];
    if(component[root]>=0)continue;
    const id=members.length, current=[], stack=[root];
    component[root]=id;
    while(stack.length) {
      const u=stack.pop(); current.push(u);
      if((++visits&2047)===0)deadline();
      for(const v of reverse[u])if(component[v]<0) { component[v]=id; stack.push(v); }
    }
    members.push(current);
  }




const nonreference=u=>{const r=rows[endRow(u)];return r.x!==U[r.p];};
const summaries=members.map((m,id)=>({id,nodes:m.length,cyclic:m.length>1||adj[m[0]].includes(m[0]),nonreference_x_nodes:m.reduce((n,u)=>n+(nonreference(u)?1:0),0)})),cyclic=summaries.filter(s=>s.cyclic),nonref=cyclic.filter(s=>s.nonreference_x_nodes>0);
let cycle=null,rank=null;
if(nonref.length){
 let first=-1;for(let u=0;u<count;u++)if(summaries[component[u]].cyclic&&nonreference(u)){first=u;break;}
 need(first>=0,"nonreference recurrent node");
 const cid=component[first],next=adj[first].find(v=>component[v]===cid);
 need(next!==undefined,"internal cyclic edge");let ids;
 if(next===first)ids=[first];
 else{
  const previous=new Int32Array(count);previous.fill(-1);const queue=[next];previous[next]=next;
  for(let at=0;at<queue.length&&previous[first]<0;at++)for(const v of adj[queue[at]])if(component[v]===cid&&previous[v]<0){previous[v]=queue[at];queue.push(v);}
  need(previous[first]>=0,"SCC return path");const path=[first];
  for(let u=first;u!==next;){u=previous[u];path.push(u);}path.reverse();ids=[first].concat(path.slice(0,-1));
 }
 const dense=ids.map(endRow),n=ids.length;need(n>0&&n%6===0,"actual six-clock closing cycle");
 for(let i=0;i<n;i++){
  const u=ids[i],v=ids[(i+1)%n],pu=nodes[u][0],pv=nodes[v][0];
  need(adj[u].includes(v)&&g.adjacency[pu].includes(pv),"cycle exact retained parent edge");
  need(rows[dense[(i+1)%n]].p===(rows[dense[i]].p+1)%6,"cycle actual phase seam");
  for(let j=0;j<5;j++)need(base[pu].path[j]===dense[((i-4+j)%n+n)%n],"cycle original five-row wraps");
  const out=unpack(nodes[u][1]).map((q,c)=>mon.step(q,token(dense[(i+1)%n],c)));
  need(out.every(s=>!s.hit)&&pack(out.map(s=>s.next))===nodes[v][1],"cycle exact eighteen-row monitor seam");
  need(wordMask(Array.from({length:18},(_,j)=>dense[(i+j)%n]))===0,"eighteen-row predicate on every cyclic wrap");
 }
 const linkedWindows=[];
 for(let i=0;i<n;i++)if(rows[dense[i]].p%2===0){
  const pu=nodes[ids[(i+4)%n]][0],pv=nodes[ids[(i+5)%n]][0];
  const q11u=lineage(pu).q11,q11v=lineage(pv).q11,e=edgeRecords.get(q11u+","+q11v);
  need(e&&e.length===6&&e[2]===0,"cycle inherited retained linked edge");
  const ds=Array.from({length:6},(_,j)=>dense[(i+j)%n]),caseIds=e.slice(3);
  for(let c=0;c<3;c++){
   const p=ds.map(d=>rows[d][COL[c]]).concat(ds.slice(0,5).map(d=>lows[d][c]),ds.slice(0,5).map(d=>highs[d][c]));
   const old=eleventh.linked_cases[caseIds[c]];
   need(old&&old.supported===true&&same(old.parameters,p),"exact saved positive linked tuple lookup");
  }
  linkedWindows.push({start_offset:i,case_ids:caseIds});
 }
 cycle={length:n,component_id:cid,
  row_fields:["product_id",...expectedFields.map((f,i)=>i===0?"seventeenth_parent_id":f),"four_six_eighteen_prefix_code"],
  rows:ids.map(u=>[u,...lineage(nodes[u][0]).raw,nodes[u][1]]),
  linked_window_cases:linkedWindows,linked_case_source:CURRENT,
  all_parent_edges:true,all_five_row_wraps:true,all_new_four_six_eighteen_word_wraps:true,all_monitor_seams:true,
  all_old_masks_retained_by_parent_edges:true,all_linked_witnesses_are_saved_lookups:true,
  nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),
  lean_verified:false,hidden_witnesses_shared_only_within_each_old_window:true,hidden_period_assumed:false,physical_realization_claimed:false};
}else{
 const edges=Array.from({length:members.length},()=>new Set()),indegree=new Int32Array(members.length);
 for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])edges[component[u]].add(component[v]);
 for(const a of edges)for(const v of a)indegree[v]++;
 const queue=[];for(let i=0;i<indegree.length;i++)if(indegree[i]===0)queue.push(i);
 for(let at=0;at<queue.length;at++)for(const v of edges[queue[at]])if(--indegree[v]===0)queue.push(v);
 need(queue.length===members.length,"condensation acyclic");const values=new Int32Array(members.length);
 for(let i=queue.length-1;i>=0;i--)for(const v of edges[queue[i]])values[queue[i]]=Math.max(values[queue[i]],values[v]+1);
 for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])need(values[component[u]]>values[component[v]],"strict cross-component rank");
 need(cyclic.every(s=>s.nonreference_x_nodes===0),"reference-only cyclic components");
 rank={status:"COMPUTATIONAL_CERTIFICATE_CANDIDATE_PENDING_LEAN",component_values:Array.from(values),strict_on_cross_component_edges:true,every_cyclic_component_has_reference_x:true,physical_coverage_claimed:false,uniform_stabilization_time_claimed:false};
}



 deadline();stage="serialization";
 const cutCounts=[0,0,0],copyHistogram=Array(9).fill(0);
 for(const cut of cuts)for(let c=0;c<3;c++)if(cut[2]&(1<<c))cutCounts[c]++;
 for(const n of copies){need(n>=1&&n<=8,"all original parent IDs retained within eight copies");copyHistogram[n]++;}
 need(same(parent,JSON.parse(raws[13])),"original query17 payload unchanged");
 const result={
  schema:"p196-saved-seventeenth-sparse-four-six-eighteen-product-v1",status:"COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN",
  ancestor_inputs:INPUTS,tenth_input:PARENT,eleventh_input:CURRENT,twelfth_input:PARENT12,thirteenth_input:PARENT13,fourteenth_input:PARENT14,fifteenth_input:PARENT15,sixteenth_input:PARENT16,parent_input:PARENT17,accepted_prerequisites:accepted,
  parent_execution:{"program":{"blob":"f5b5874d60876c06afd1386746e4ad9f850ab3eb","sha256":"afdbc2646c980a38e79a322db5eb0af9a06455e6cf9bd21660f677ba4007383b","bytes":63353},"driver":{"blob":"a44fc63c7976ca5301cc8bf95d2c1e47749a953b","sha256":"77cd5a0f4d30619e0b974604d9850abc4d564d37b113d2c455f3e1cc32f8d232","bytes":3108},"plan":{"blob":"94e902e435467c41377cc8037df6439f6ea995f8","sha256":"76c5f8de87ff4f74f130f24c1ad459667bd7045e7764a68374432fa2fc9c235d","bytes":38467},"acceptance_bundle":{"blob":"011ec5bc234faf27c7d7d1c16a5a65f3e2c39319","sha256":"2e8eb945dd2e5b378e40e4d7fe765068f00b44c3b55ddceab4db37cfc58edf5c","bytes":25949,"status":"ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"},"terminal_guard":{"blob":"58f3090275e6ddbd9fe98bdf2d3b3dd75ddfe410","sha256":"a12639ef1e0d1af29ed12006e60c9e66232110c9c7a688fbeeeb045ccdd2c6c4","bytes":4310},"status":"RETURNED","invocations":1},
  monitor_source:{"blob":"80caf80342e91cce4478329cca12f7323f15362c","sha256":"1cd9511d2d32df3a7f1a5a3e278ace1e9d103fedd1a9432f5009fcb75f6c19ac","bytes":2650},
  new_predicate:{name:"SparseFourSixEighteen",coefficients:mon.WORD,fixed_lows:[mon.FIXED_LOW],all_other_source_lows_free:true,target17_inlet_free:true},
  predicate_scope:{columns:COL,even_start_only:true,parity_checked_only_at_offset0:true,coefficient_offsets:[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],low_offsets:[6],target17_inlet_free:true,
   actual_lows:["b","floor((w+b)/10)","floor((z+floor((w+b)/10))/10)"],
   family_index:"column0,1,2=w,z,x",rejection_bits:"bit(column); union rejection counts each product arrow once",same_hidden_witness_selection_used:false},
  parent_nodes:N17,parent_arrows:PARENT17.edges,product_nodes:count,candidate_product_transitions:evaluations,
  rejected_transitions:cuts.length,remaining_product_transitions:edgeCount,cuts_by_column:cutCounts,copies_per_parent_histogram:copyHistogram,
  inherited_linked_cases:{source:CURRENT,case_count:eleventh.linked_cases.length,no_new_search:true,no_selected_witness_rejection:true},
  graph:{node_fields:["seventeenth_parent_id","four_six_eighteen_prefix_code"],nodes,adjacency:adj,parent_graph:g,
   seed_product_ids_in_parent_order:seed,first_discovery_parent:discovery,all_parent_ids_preserved:true,
   original_numeric_ids_are_canonical_seed_ids:true,copies_per_parent:copies,
   every_edge_projects_to_exact_retained_parent_edge:true,all_inherited_masks_and_history_payloads_retained:true,
   rejected_fields:["source_product_id","target_seventeenth_parent_id","three_column_bit_mask","dense_eighteen_row_word"],rejected:cuts},
  monitor_mapping:{radix:19,packed_code:"qw+19*qz+361*qx",token_map:"Identity: exact original phase, coefficient and low inlet",states:{empty:0,single_prefix_lengths1_through17:[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],overlap_state18:[1,12]},
   reset:"empty, then the exact saved five-row history for each original parent; subsequent transitions are persistent",
   compatibility:"all19 possible initial states scanned through those same five tokens; every discovered state belongs to the resulting at-most-two set",
   all_prefix_semantics:true,hit_separate_from_delta:true,all_original_parent_states_seeded:true,pointwise_physical_coverage_claimed:false},
  analysis:{component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,cyclic_component_count:cyclic.length,nonreference_x_cyclic_component_count:nonref.length,cycle,rank,
   nonreference_definition:"Current x differs from the fixed six-phase uniform boundary.",one_new_scc_only:true,old_SCC_repeated:false,uniform_stabilization_time_claimed:false},
  controls:{...controls,direct_discovery_word_checks:directChecks,saved_query17_word_masks:oldMasks,saved_query17_all_rotations_rejected:oldRotations,
   saved_query17_w_arbitrary_initial_state_rejections:arbitraryInitialCycleRejections,maximum_arbitrary_initial_hit:maximumArbitraryInitialHit,
   uniform_reference_six_cycle_parent_ids:uniformParent,uniform_reference_six_cycle_product_ids:uniformProduct,
   all_uniform_seams_retained:true,uniform_new_monitor_codes:uniformProduct.map(u=>nodes[u][1]),uniform_new_monitor_states_all_zero:true,all_parent_numeric_ids_preserved:true,original_parent_payload_unchanged:true},
  coordinate_scope:{observed_columns:"w=K,z=K+1,x=K+2",core_c:["K+1","K+2","K+3"],common_width:"K+5<M",
   standalone_new_word:"origin(u)+6<=K through all eighteen rows; even t; t+17<=T; target17 inlet unrestricted",
   combined_prior_masks:"Every old parent-graph, uniform-boundary, coordinate and origin hypothesis remains separate. A longer new source horizon does not prove old parent membership.",
   physical_monitor:"FinitePhysicalSparseFourSixEighteenMonitor uses one actual row/parity/inlet stream over s+n<=T, with origin(u)+6<=K for s<=u<s+n.",
   normalized_code_monitor:"FiniteEncodedSparseFourSixEighteenMonitor requires one fixed-rotation normalizedEncodedRow equality for every observed source row; it preserves actual parity and all three low inlets. It supplies only this new monitor, not inherited parent membership or old monitor admissibility.",
   coverage:"Entry, local successor completeness, actual core/history membership, exact encoding, and all inherited monitor admissibility remain separate proof obligations.",
   hidden_period_assumed:false,all_time_fixed_K_claimed:false,physical_converse_claimed:false},
  resources:{declared_limits:LIMIT,elapsed_ms:Date.now()-started,maximum_discovery_depth:depth.reduce((a,b)=>Math.max(a,b),0),memory_measured:false},
  execution:{invocations:1,new_retained_prefix_products:1,new_SCC_analyses:1,new_support_searches:0,old_support_searches:0,old_queries_repeated:0,old_filters_repeated:0,compiler_or_checker_calls:0,external_durable_consumed_guard_required:true},
  scope:"One additional necessary eighteen-row restriction on one immutable saved graph. Counts, cycle, rank and table coverage remain computational pending separate Lean certificates.",
  lean_verified:false,physical_realization_claimed:false,P196_decided:false
 };
 const encoded=JSON.stringify(result);need(bytes(encoded)<=LIMIT.result_bytes,"fixed result byte bound");deadline();return result;
 }catch(error){
  return{schema:"p196-saved-seventeenth-sparse-four-six-eighteen-product-v1",status:"INCOMPLETE",stage,reason:String(error&&error.message||error),
   parent_input:PARENT17,statistics:{candidate_product_transitions:evaluations},
   execution:{invocations:1,no_adoptable_adjacency:true,automatic_retry_permitted:false,old_query_or_checker_repeated:false},elapsed_ms:Date.now()-started};
 }
}
return Object.freeze({refine});
}
