'use strict';
// Source/domain application audit. Imported producer modules are byte-identical copies.
// Their CLI entry points do not execute when required.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert');
const {capCSP}=require('./inputs/csp.js');
const {prepareJoined,unpackFrontier,packFrontier}=require('./inputs/row-support.js');
const read=n=>fs.readFileSync(path.join(__dirname,'inputs',n),'utf8');
const json=n=>JSON.parse(read(n));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const blob=b=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');
function inputHashes(){return Object.fromEntries(fs.readdirSync(path.join(__dirname,'inputs')).sort().map(n=>{
  const p=path.join(__dirname,'inputs',n),b=fs.readFileSync(p);
  return[n,{bytes:b.length,sha256:sha(b),git_blob:blob(b),mode:fs.statSync(p).mode&0o777}];
}));}
const inputs=inputHashes(),saved=json('joined-frontier.json'),fixture=json('w20_scalar_fixture.json'),table=json('tables.json');
const pins={'csp.js':'ec1811adda888d0f2542803305cd5d14826c1fdc','row-support.js':'8aa2b80b467c3747b9b42898fc2844123a5713a9',
  'joined-frontier.json':'c517d88c4f197113975062ea5fc92b372714985b','tables.json':'0d1ce710b6b77da7dd4837d26f95e65f75d1f2b3',
  'T240Spec.lean':'de7351243e4138128234e625253cd72c0a45e6e8','w20_scalar_fixture.json':'08c39e2bc0f395a58018ff723c5a127df241d689'};
for(const [f,pin]of Object.entries(pins))assert.strictEqual(inputs[f].git_blob,pin,f);
for(const x of Object.values(inputs))assert.strictEqual(x.mode,0o444,'input copies must be read-only');
assert.strictEqual(saved.engine_git_blob,pins['row-support.js']);
assert.strictEqual(saved.original_csp_git_blob,pins['csp.js']);
assert.strictEqual(saved.status,'UNKNOWN');
assert.strictEqual(json('checkpoint.json').status,'RETIRED_OVERLAP');
assert.strictEqual(table.period,240);assert.strictEqual(table.odd_width.length,240);
assert(table.odd_width.every(x=>Number.isInteger(x)&&x>=0&&x<11));
const P=prepareJoined(capCSP(23,fixture,240,0)),state=unpackFrontier(saved);
const savedText=JSON.stringify(saved),packedText=JSON.stringify(packFrontier(state));
assert.strictEqual(savedText,packedText);
assert.strictEqual(P.constraints.length,16800);assert.strictEqual(P.domains.length,28096);
assert.strictEqual(state.stack.length,19);
const match=/def leftRows : List \(List Nat\) := (\[[\s\S]*?\n\])\n\ndef leftRow/.exec(read('T240Spec.lean'));
assert(match);const rows=JSON.parse(match[1]);assert.deepStrictEqual(rows,fixture.left_rows);
const scalar=[8,16,14,10,2,4];
function norm(xs,c){for(const x of xs)c=Math.floor((x+c)/10);return c;}
function low(t,j){const r=rows[t%8];return norm(r.slice(0,j%20),norm(r.concat(r),0));}
function high(t,j){const r=rows[t%8],rr=r.slice().reverse();return norm(r.slice(j%20).reverse(),norm(rr.concat(rr),0));}
function hd(t,j){return(rows[t%8][j%20]+high(t,j+1))%10;}
function cv(v){assert(/^const\d+$/.test(P.names[v]));const x=Number(P.names[v].slice(5));assert.strictEqual(P.domains[v],1<<x);return x;}
let checkedCells=0,checkedBoundaries=0,closureTargets=0;
for(let t=0;t<240;t++){
  const cut=Math.floor((t+3)/4),g=1-t%2,a=t%4===0?1:0,nt=(t+1)%240,c=scalar[t%6]>=10?1:0,sd=(scalar[t%6]+c)%10;
  assert.strictEqual(P.cuts[t],cut);assert.strictEqual(P.masks[t],a);
  assert.deepStrictEqual(P.left.rows[t],rows[t%8]);assert.deepStrictEqual(P.right.rows[t],[scalar[t%6]]);
  assert.strictEqual(P.left.low[t][cut%20],low(t,cut));assert.strictEqual(P.left.high[t][cut%20],high(t,cut));
  assert.strictEqual(P.left.dh[t][(cut+19)%20],hd(t,cut+19));
  assert.strictEqual(P.right.low[t][0],c);assert.strictEqual(P.right.high[t][0],c);
  assert.strictEqual(P.right.dl[t][0],sd);assert.strictEqual(P.right.dh[t][0],sd);
  assert.strictEqual(P.domains[P.C[t][0]],1<<low(t,cut));assert.strictEqual(P.domains[P.H[t][0]],1<<high(t,cut));
  assert.strictEqual(P.domains[P.C[t][23]],1<<c);assert.strictEqual(P.domains[P.H[t][23]],1<<c);
  for(let i=0;i<23;i++){
    const x=P.X[t][i],k=t*70+3*i;
    assert.strictEqual(x,t*23+i);assert.strictEqual(P.names[x],'x_'+t+'_'+i);
    assert.deepStrictEqual(P.constraints[k].vars,[x,P.C[t][i],P.U[t][i],P.C[t][i+1]]);
    assert.deepStrictEqual(P.constraints[k+1].vars,[x,P.H[t][i+1],P.V[t][i],P.H[t][i]]);
    const s=P.constraints[k+2];assert.strictEqual(s.vars[0],P.U[t][i]);
    if(g&&i===0)assert.strictEqual(cv(s.vars[1]),hd(t,cut+19));else assert.strictEqual(s.vars[1],P.V[t][g?i-1:i]);
    if(i>=a){assert.strictEqual(s.vars[2],P.X[nt][i-a]);if(t===239)closureTargets++;}
    else assert.strictEqual(cv(s.vars[2]),rows[nt%8][(cut+i)%20]);
    assert.strictEqual(P.stripMaps[t].cells[i][0],x);checkedCells++;
  }
  const right=P.constraints[t*70+69];assert.strictEqual(right.label,'right_'+t);
  assert.strictEqual(cv(right.vars[0]),sd);
  if(g)assert.strictEqual(right.vars[1],P.V[t][22]);else assert.strictEqual(cv(right.vars[1]),sd);
  if(a)assert.strictEqual(right.vars[2],P.X[nt][22]);else assert.strictEqual(cv(right.vars[2]),scalar[nt%6]);
  checkedBoundaries++;
}
assert.strictEqual(closureTargets,23);
for(const d of [saved.rootDomains,...state.stack.map(f=>f.domains)]){
  assert.strictEqual(d.length,P.domains.length);
  for(let v=0;v<d.length;v++)assert(d[v]>0&&(d[v]&P.domains[v])===d[v],'domain '+v);
}
function boundaryAudit(d){
  let scalarTails=0,oddPreTail=0,vLastFixed=0;const records=[];
  for(let t=0;t<240;t++){
    scalarTails+=d[P.X[t][22]]===1<<scalar[t%6];
    if(t%2)oddPreTail+=d[P.C[t][22]]===1<<P.right.low[t][0];
    else{
      const sd=P.right.dl[t][0],nt=(t+1)%240,q=P.constraints[t*70+69];
      const possible=q.table.filter(tup=>tup.every((v,k)=>d[q.vars[k]]&(1<<v))).reduce((m,tup)=>m|(1<<tup[1]),0);
      assert.strictEqual(scalar[nt%6],2*sd);
      assert.strictEqual(d[P.X[nt][22]],1<<scalar[nt%6]);
      assert.strictEqual(possible,1<<sd,'right guard final high digit');
      vLastFixed+=d[P.V[t][22]]===1<<sd;
      records.push({t,moving:t%4===0,scalarDigit:sd,actualVLastMask:d[P.V[t][22]],rightSupportMask:possible});
    }
  }
  return{scalarTails,oddPreTail,clockOneVLastFixed:vLastFixed,totalClockOne:120,records};
}
function unchanged(){
  assert.strictEqual(JSON.stringify(saved),savedText);assert.strictEqual(JSON.stringify(packFrontier(state)),packedText);
  assert.deepStrictEqual(inputHashes(),inputs);return true;
}
const audit={status:'PASS_COMPUTATIONAL_MAPPING_AUDIT',width:23,period:240,checkedCells,checkedBoundaries,closureTargets,
  variables:P.domains.length,constraints:P.constraints.length,originalRowIDsPreserved:true,
  coefficientIDs:'X[t][i]=23*t+i, t=0..239, i=0..22',mask:'bit v means v=0..18 allowed',
  columnOrder:'original source-list / low-normalization order, no reversal or row rotation',
  states:11,start:0,transition:'(r+(i even ? 1 : 10)*v)%11',target:'tables.json odd_width[t]',
  stripBoundaryQualification:'all start/end states initially allowed; actual boundary masks occur in tuple fields; right_t scalar/output guard is a separate unchanged original constraint',
  cursorInterpretation:'deepest saved frame before its next alternative;18 ancestor decisions already present, no new branch fixed',
  cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,lastVariable:state.stack.at(-1).v,
    lastName:P.names[state.stack.at(-1).v],lastNext:state.stack.at(-1).next,lastValues:state.stack.at(-1).values},
  retired:'checkpoint.json is the unrelated width11 RETIRED_OVERLAP cursor',
  targetRows:P.X.map((ids,t)=>({t,ids,residue:table.odd_width[t]}))};
module.exports={P,state,saved,table,inputs,sha,boundaryAudit,unchanged,audit};
