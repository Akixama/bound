export const money = value => Number.isFinite(value) && value > 0
  ? new Intl.NumberFormat('en-US', { style: 'currency', currency: 'USD', maximumFractionDigits: value >= 1e6 ? 1 : 0, notation: value >= 1e6 ? 'compact' : 'standard' }).format(value)
  : '—';

export const number = value => new Intl.NumberFormat('en-US').format(value || 0);

export const age = ts => {
  if (!ts) return '—';
  const mins = Math.max(0, Math.floor((Date.now() - ts) / 60000));
  return mins < 60 ? `${mins}m` : mins < 1440 ? `${Math.floor(mins / 60)}h` : `${Math.floor(mins / 1440)}d`;
};

export const change = value => Number.isFinite(value) ? `${value > 0 ? '+' : ''}${value.toFixed(1)}%` : '—';

export const validMint = value => /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(value || '');

export const shortMint = value => value ? `${value.slice(0, 4)}…${value.slice(-4)}` : '—';

// Liquidity for a token row: a launchpad curve has no pool to report yet.
export const liquidity = token => token?.onCurve ? 'On curve' : token && token.liquidityReported === false ? 'Not reported' : money(token?.liquidityUsd);
