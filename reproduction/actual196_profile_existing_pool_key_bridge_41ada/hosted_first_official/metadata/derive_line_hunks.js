function deriveLineHunks(before, after, derive, H) {
  const lines = s => s.match(/[^\n]*\n|[^\n]+$/g) || [];
  const a=lines(before), b=lines(after), n=a.length, m=b.length;
  if(n*m>1000000) throw Error("Bounded metadata line comparison");
  const dp=Array.from({length:n+1},()=>new Uint16Array(m+1));
  for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)dp[i][j]=a[i]===b[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
  const ao=[0],bo=[0];for(const s of a)ao.push(ao.at(-1)+s.length);for(const s of b)bo.push(bo.at(-1)+s.length);
  const runs=[];let i=0,j=0,start=null;
  function close(){if(start){runs.push({ai:start.i,aj:i,bi:start.j,bj:j});start=null;}}
  while(i<n||j<m){
    if(i<n&&j<m&&a[i]===b[j]){close();i++;j++;}
    else{if(!start)start={i,j};if(i<n&&(j===m||dp[i+1][j]>=dp[i][j+1]))i++;else j++;}
  }
  close();let current=before;const ops=[];
  for(const r of runs.reverse()){
    let left=r.ai, end=ao[r.aj], startAt=ao[r.ai], replacement=after.slice(bo[r.bi],bo[r.bj]);
    if(left===r.aj){if(left>0)left--;else end=ao[Math.min(n,r.aj+1)];}
    let from=current.slice(ao[left],end);
    while((!from||current.split(from).length-1!==1)&&left>0){left--;from=current.slice(ao[left],end);}
    if(!from||current.split(from).length-1!==1)throw Error("Unique line context required");
    const to=current.slice(ao[left],startAt)+replacement+current.slice(ao[r.aj],end);
    ops.push({from,to,count:1});current=current.replace(from,to);
  }
  if(current!==after)throw Error("Line-hunk reconstruction mismatch");
  return derive(before,ops,H);
}
