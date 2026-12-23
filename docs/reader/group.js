{
  const canonical=k=>D.fold[k]||k;
  const unique=xs=>[...new Set(xs.map(canonical))];
  for(const {keys,title,claim} of bundles){
    const [root,...rest]=keys;
    for(const k of rest){
      D.fold[k]=root;
      D.ids[k]=D.ids[root];
      D.records[root].push(...D.records[k]);
      delete D.records[k];
    }
    D.keywords[root]=unique(keys.flatMap(k=>D.keywords[k]||[])).concat(rest);
    for(const row of D.records[root])Object.assign(row,{title,claim});
  }
  for(const [k,v] of Object.entries(D.fold))D.fold[k]=canonical(v);
  for(const [k,rows] of Object.entries(D.records))
    for(const r of rows)r.inputs=unique(r.inputs).filter(v=>v!==k);
  for(const group of D.groups)group.members=unique(group.members);
  for(const state of D.states){
    for(const {keys} of bundles)for(const key of keys.slice(1))delete state.statuses[key];
    state.changed=unique(state.changed);
    for(const graph of Object.values(state.results)){
      const updated={};
      for(const [k,inputs] of Object.entries(graph)){
        const id=canonical(k);
        updated[id]=unique([...(updated[id]||[]),...inputs]).filter(v=>v!==id);
      }
      for(const k of Object.keys(graph))delete graph[k];
      Object.assign(graph,updated);
    }
  }
}
