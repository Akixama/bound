import React, { useState } from 'react';

export default function TokenAvatar({ token, size = 32 }) {
  const [failed, setFailed] = useState(false);
  return <span className="token-avatar" style={{ width: size, height: size }}>
    {token?.image && !failed
      ? <img src={token.image} alt="" loading="lazy" onError={() => setFailed(true)}/>
      : <span>{(token?.symbol || '?').slice(0, 1).toUpperCase()}</span>}
  </span>;
}
