'use strict';
// Deterministic reference scheduler for ordinary tables plus complete even rows.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert/strict');
const filter=require('./path_filter.js').filter;
const mappingPath=path.join(__dirname,'../../even_row_diagnostic/mapping.json');
const bytes=fs.readFileSync(mappingPath),mappingSha=crypto.createHash('sha256').update(bytes).digest('hex');
assert.equal(mappingSha,'df57ae6eafa5f70196301d7796b540fe04df07d1522c617027170a99bcde4b66');
const mapping=JSON.parse(bytes),rows=mapping.strips,contexts=new WeakMap();
assert.equal(rows.length,114);
const vals=m=>{const out=[];for(let x=0;x<19;x++)if(m&(1<<x))out.push(x);return out;};

function attach(c){
 if(contexts.has(c))return contexts.get(c);
 assert(c.width===13&&c.rotation===0&&c.dom.length>=20547&&c.cons.length>=14279&&c.rels.length>=27);
 const owner=new Int32Array(c.dom.length);owner.fill(-1);
 for(let ri=0;ri<114;ri++){
  const row=rows[ri];assert.equal(row.phase,2*ri);assert.equal(row.rows.length,17);
  const claim=v=>{assert(v>=0&&v<c.dom.length);assert(owner[v]<0||owner[v]===ri);owner[v]=ri;};
  row.rows.forEach((cell,j)=>{
   const v=cell.variables,ids=cell.original_constraints;assert.equal(v.length,9);assert.equal(ids.length,3);
   v.forEach(claim);assert(ids.every(i=>i>=0&&i<12312));
   const l=c.cons[ids[0]],h=c.cons[ids[1]],s=c.cons[ids[2]];
   assert(l[2]===row.phase&&h[2]===row.phase&&s[2]===row.phase);
   assert(l[3]==='actual_low'&&h[3]==='actual_high'&&s[3]==='complete_window');
   assert.deepEqual(l[1],[v[0],v[1],v[2],v[3]]);
   assert.deepEqual(h[1],[v[0],v[4],v[5],v[6]]);
   assert.deepEqual(s[1],[v[2],v[7],v[8]]);
   if(j<13)assert.equal(v[0],c.q[row.phase][j]);
   if(j){const p=row.rows[j-1].variables;assert(p[3]===v[1]&&p[4]===v[6]&&p[5]===v[7]);}
  });
  row.left_variables.forEach(claim);row.right_variables.forEach(claim);
  const first=row.rows[0].variables,last=row.rows[16].variables;
  assert.deepEqual(row.left_variables,[first[1],first[6],first[7]]);
  assert.deepEqual(row.right_variables.slice(0,3),[last[3],last[4],last[5]]);
  const lp=c.cons[row.left_pad_constraint],rp=c.cons[row.right_pad_constraint],ts=c.cons[row.terminal_sum_constraint];
  assert(lp[2]===row.phase&&rp[2]===row.phase&&ts[2]===row.phase);
  assert(lp[3]==='highLeft'&&rp[3]==='lowHead'&&ts[3]==='complete_window');
  assert.deepEqual(lp[1],[row.left_variables[1],row.left_variables[2]]);
  assert.deepEqual(rp[1],[row.right_variables[0],row.right_variables[3]]);
  assert.deepEqual(ts[1],[row.right_variables[3],row.right_variables[2],row.right_variables[4]]);
  assert.equal(c.rels[lp[0]].name,'pad_'+row.high_left.join('_'));
  assert.equal(c.rels[rp[0]].name,'pad_'+row.low_head.join('_'));
  const all=[...new Set([...row.rows.flatMap(x=>x.variables),...row.left_variables,...row.right_variables])].sort((a,b)=>a-b);
  assert.deepEqual(row.all_variables,all);
 }
 const context={owner};contexts.set(c,context);return context;
}

function propagate(c,initial,cache){
 const {owner}=attach(c),queue=Array.from(initial),queued=new Uint8Array(c.cons.length);
 for(const ci of queue)queued[ci]=1;
 const pendingRows=[],rowQueued=new Uint8Array(114);
 const enqueueRow=v=>{const ri=owner[v];if(ri>=0&&!rowQueued[ri]){pendingRows.push(ri);rowQueued[ri]=1;}};
 for(const ci of initial)for(const v of c.cons[ci][1])enqueueRow(v);
 const union=(rid,k,d)=>{
  const key=rid+','+k+','+d;if(cache.has(key))return cache.get(key);
  let m=0n;for(const x of vals(d))m|=c.rels[rid].masks[k][x];cache.set(key,m);return m;
 };
 let pos=0,rpos=0;
 while(pos<queue.length||rpos<pendingRows.length){
  while(pos<queue.length){
   const ci=queue[pos++];queued[ci]=0;const[rid,vs,t,kind]=c.cons[ci],rel=c.rels[rid];let a=c.alive[ci];c.stats.visits++;
   for(let k=0;k<vs.length;k++)a&=union(rid,k,c.dom[vs[k]]);
   if(a===0n){c.stats.conflicts++;c.failure={constraint:ci,phase:t,kind,variables:vs,domains:vs.map(v=>c.dom[v])};return false;}
   if(a!==c.alive[ci]){c.trail.push(['a',ci,c.alive[ci]]);c.alive[ci]=a;}
   for(let k=0;k<vs.length;k++){
    const v=vs[k],d=c.dom[v];let allowed=0;
    for(const x of vals(d))if((rel.masks[k][x]&a)!==0n)allowed|=1<<x;
    if(allowed!==d){assert(allowed!==0,'empty support bug');c.stats.reductions++;c.trail.push(['d',v,d]);c.dom[v]=allowed;
     for(const cj of c.adj[v])if(cj!==ci&&!queued[cj]){queue.push(cj);queued[cj]=1;}
     enqueueRow(v);
    }
   }
  }
  if(rpos===pendingRows.length)break;
  const ri=pendingRows[rpos++];rowQueued[ri]=0;const row=rows[ri];c.stats.visits++;
  const result=filter(row.rows.map(x=>x.variables.map(v=>c.dom[v])),
   row.left_variables.map(v=>c.dom[v]),row.right_variables.map(v=>c.dom[v]),row.high_left,row.low_head);
  if(!result.ok){
   c.stats.conflicts++;c.failure={constraint:c.cons.length+ri,phase:row.phase,kind:'necessary_even_row_path',
    variables:row.all_variables.slice(),domains:row.all_variables.map(v=>c.dom[v])};return false;
  }
  const projected=new Map();
  const project=(v,support)=>{
   assert(support!==0&&(support&~c.dom[v])===0,'Path support must be a nonempty subset');
   if(projected.has(v))assert.equal(projected.get(v),support,'Aliased path projections disagree');
   else projected.set(v,support);
  };
  row.rows.forEach((cell,j)=>cell.variables.forEach((v,k)=>project(v,result.cells[j][k])));
  row.left_variables.forEach((v,k)=>project(v,result.left[k]));
  row.right_variables.forEach((v,k)=>project(v,result.right[k]));
  for(const[v,support]of projected)if(support!==c.dom[v]){
   c.stats.reductions++;c.trail.push(['d',v,c.dom[v]]);c.dom[v]=support;
   for(const ci of c.adj[v])if(!queued[ci]){queue.push(ci);queued[ci]=1;}
   enqueueRow(v);
  }
 }
 return true;
}
module.exports={attach,propagate,rows,mappingSha};
