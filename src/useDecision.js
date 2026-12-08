import { useEffect, useState } from 'react';

// One request per mint and rule set, shared by the goal view and the inspection drawer.
const cache = new Map();

function request(mint, rules) {
  const key = `${mint}|${JSON.stringify(rules)}`;
  if (!cache.has(key)) {
    const pending = fetch('/api/decision', {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ mint, rules })
    }).then(async response => {
      const data = await response.json();
      if (!response.ok) throw Error(data.error || 'Inspection unavailable');
      return data;
    });
    pending.catch(() => cache.delete(key));
    cache.set(key, pending);
  }
  return cache.get(key);
}

export default function useDecision(mint, rules) {
  const [state, setState] = useState({ busy: false, result: null, error: '' });
  useEffect(() => {
    if (!mint) { setState({ busy: false, result: null, error: '' }); return; }
    let live = true;
    setState({ busy: true, result: null, error: '' });
    request(mint, rules)
      .then(result => live && setState({ busy: false, result, error: '' }))
      .catch(error => live && setState({ busy: false, result: null, error: error.message }));
    return () => { live = false; };
  }, [mint, rules]);
  return state;
}
