function reproduceNeutralRange(baseDataText,searchText,finalizer) {
 const base=JSON.parse(baseDataText),values=[9,10,12,13,14];
 const seeds=base.seeds.flatMap(w=>values.map(v=>w.slice(0,6).concat(v)));
 const previous={nodes:base.nodes,frontier:seeds,mismatches:[]};
 const run=new Function(searchText)();
 return finalizer(run(previous,512),base);
}
// Exact old cache0986f7fcc94ef0672df41ecad0fffee23d585d50.
// Selected16-filter searchaa39ece3fcf09f1db77e7199a669ec0484e1b184.
// Only92 new inverse rows are generated; all31 cache keys are skipped.
// The finalizer is a separately saved function; no accepted provider is invoked.
