function instantiateMiniSat(source, logs) {
  const console={log:(...xs)=>logs.push(xs.map(String).join(" ").slice(0,500))};
  const factory=eval("(function(){"+source+";return C_MINISAT;})()");
  const M=factory();M._createTheSolver();
  return {M,
    addClause(clause){const sp=M.Runtime.stackSave();try{
      const ptr=M.allocate((clause.length+1)*4,"i32",M.ALLOC_STACK);
      for(let i=0;i<clause.length;i++)M.setValue(ptr+i*4,clause[i],"i32");
      M.setValue(ptr+clause.length*4,0,"i32");return !!M._addClause(ptr);
    }finally{M.Runtime.stackRestore(sp);}},
    solve(){return !!M._solve();},
    model(){const n=M._getNumVars(),p=M._getSolution(),a=[null];for(let i=0;i<n;i++)a.push(M.getValue(p+i,"i8")===0);return a;}
  };
}
